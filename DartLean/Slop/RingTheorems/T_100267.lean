module

public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.Slop.RingProperties.P_102.Def

@[expose] public section

universe u

open CategoryTheory

namespace DartLean

/-! # `T_100267` — a right cogenerator ring has an essential left socle

**Citation** (`T_100267/CITE.yaml`): F. Kasch, *Modules and Rings*, LMS Monographs 17, Academic
Press (1982), Chapter 12, Exercise 9(a), p. 331: if `R_R` is a cogenerator then
`Soc(_R R)` is essential in `_R R`.

Stated exactly as the entry; `T_100267_mirror` proves the left–right mirror too, so the LOG row
has `symmetric: false` (the entry recorded `symmetric: true`).  Kasch's hint (a maximal right ideal `T ⊇ r(x)`) only produces
`y ∈ Rx` with `yR` simple, i.e. it proves that the *right* socle meets every nonzero left ideal.
The missing step — a minimal *left* ideal inside `Rx` — is supplied here by an injective
module: embed `S = R/T` in an injective right module `E`, separate `ι(1̄)` by `f : E → R`, and
put `k = f(ι(1̄))`.  For every `z ∈ Rx` with `r(z) = T`, Baer's extension of `zr ↦ ι(r̄)` to `R`
gives `k ∈ Rz`; applied to `z = y` this puts `k ∈ Rx`, and applied to any `0 ≠ z ∈ Rk` it shows
`Rk` is a minimal left ideal.

The proof below is written in the left-handed mirror (`A = Rᵐᵒᵖ`, left `A`-modules). -/

namespace CogenSocle

variable {A : Type u} [Ring A]

/-- For `z` with left annihilator exactly the maximal left ideal `T`, an injective module `E`
containing `ι : A ⧸ T ↪ E` and a functional `f : E → A`, the element `f (ι 1̄)` lies in `z A`. -/
theorem exists_mul_eq {T : Ideal A} {E : Type u} [AddCommGroup E] [Module A E]
    (hE : Module.Injective A E) (ι : (A ⧸ T) →ₗ[A] E) (f : E →ₗ[A] A) {z : A}
    (hz : ∀ a : A, a * z = 0 ↔ a ∈ T) :
    ∃ d : A, z * d = f (ι (Submodule.Quotient.mk 1)) := by
  set t := LinearMap.toSpanSingleton A A z
  have hker : LinearMap.ker t = T := by
    ext a; simp [t, hz]
  set j : (A ⧸ T) →ₗ[A] A := T.liftQ t hker.ge
  have hj : Function.Injective j := by
    rw [← LinearMap.ker_eq_bot]
    exact (Submodule.ker_liftQ_eq_bot' T t hker.symm)
  obtain ⟨g, hg⟩ := (Module.Baer.of_injective hE).extension_property j hj ι
  refine ⟨f (g 1), ?_⟩
  have h1 : j (Submodule.Quotient.mk 1) = z := by simp [j, t]
  have : f (ι (Submodule.Quotient.mk 1)) = f (g z) := by
    rw [← h1, ← LinearMap.comp_apply g j, hg]
  rw [this, ← smul_eq_mul, ← map_smul, ← map_smul, smul_eq_mul, mul_one]

/-- If `T` is a maximal left ideal and `z ≠ 0` with `T z = 0`, then `l(z) = T`. -/
theorem lann_eq {T : Ideal A} (hT : T.IsMaximal) {z : A} (hz0 : z ≠ 0)
    (hTz : ∀ t ∈ T, t * z = 0) : ∀ a : A, a * z = 0 ↔ a ∈ T := by
  intro a
  refine ⟨fun ha => ?_, hTz a⟩
  by_contra haT
  obtain ⟨b, hb⟩ : ∃ b, ∃ t ∈ T, b * a + t = 1 := by
    obtain ⟨b, t, ht, h⟩ := hT.exists_inv haT
    exact ⟨b, t, ht, h⟩
  obtain ⟨t, ht, h⟩ := hb
  apply hz0
  calc z = (b * a + t) * z := by rw [h, one_mul]
    _ = b * (a * z) + t * z := by rw [add_mul, mul_assoc]
    _ = 0 := by rw [ha, hTz t ht, mul_zero, add_zero]

/-- **Core (left-handed mirror of T_100267).**  If `A` is a left cogenerator ring, every nonzero
`x` has a multiple `k = x e ≠ 0` such that `k A` is a minimal right ideal. -/
theorem exists_minimal (h : P_102.{u}.toPred A) {x : A} (hx : x ≠ 0) :
    ∃ k : A, (∃ e, k = x * e) ∧ k ≠ 0 ∧ ∀ b : A, k * b ≠ 0 → ∃ c, k * b * c = k := by
  -- Kasch's hint: a maximal left ideal `T ⊇ l(x)` and `y = x c` with `T y = 0`.
  obtain ⟨T, hTmax, hlT⟩ := Ideal.exists_le_maximal
    (LinearMap.ker (LinearMap.toSpanSingleton A A x)) (by
      intro hc; apply hx
      have : (1 : A) ∈ LinearMap.ker (LinearMap.toSpanSingleton A A x) := hc ▸ trivial
      simpa using this)
  set N : Submodule A A := Submodule.map (LinearMap.toSpanSingleton A A x) T
  have hxN : (Submodule.Quotient.mk x : A ⧸ N) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero]
    intro hmem
    obtain ⟨t, ht, htx⟩ := Submodule.mem_map.mp hmem
    simp only [LinearMap.toSpanSingleton_apply, smul_eq_mul] at htx
    have h1 : (1 - t) ∈ T := hlT (by simp [sub_mul, htx])
    exact hTmax.ne_top ((Ideal.eq_top_iff_one T).mpr (by simpa using T.add_mem h1 ht))
  obtain ⟨f, hf⟩ := h (A ⧸ N) _ hxN
  set y := x * f (Submodule.Quotient.mk 1) with hy
  have hfa : ∀ a : A, f (Submodule.Quotient.mk a) = a * f (Submodule.Quotient.mk 1) := by
    intro a
    rw [show (Submodule.Quotient.mk a : A ⧸ N) = a • Submodule.Quotient.mk 1 by
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul]
  have hy0 : y ≠ 0 := by rw [hy, ← hfa]; exact hf
  have hTy : ∀ t ∈ T, t * y = 0 := by
    intro t ht
    rw [hy, ← mul_assoc, ← hfa, (Submodule.Quotient.mk_eq_zero N).mpr
      ⟨t, ht, by simp⟩, map_zero]
  -- An injective module containing `A ⧸ T`, and a functional separating `ι 1̄`.
  let E := Injective.under (ModuleCat.of A (A ⧸ T))
  let ι : (A ⧸ T) →ₗ[A] E := (Injective.ι (ModuleCat.of A (A ⧸ T))).hom
  have hι : Function.Injective ι :=
    (ModuleCat.mono_iff_injective _).mp (Injective.ι_mono _)
  have hE : Module.Injective A E := Module.injective_module_of_injective_object A E
    (inj := Injective.injective_under (ModuleCat.of A (A ⧸ T)))
  have h1 : ι (Submodule.Quotient.mk 1) ≠ 0 := by
    rw [Ne, map_eq_zero_iff ι hι, Submodule.Quotient.mk_eq_zero]
    exact fun h1 => hTmax.ne_top ((Ideal.eq_top_iff_one T).mpr h1)
  obtain ⟨g, hg⟩ := h E _ h1
  set k := g (ι (Submodule.Quotient.mk 1))
  obtain ⟨d, hd⟩ := exists_mul_eq hE ι g (lann_eq hTmax hy0 hTy)
  replace hd : y * d = k := hd
  have hTk : ∀ t ∈ T, t * k = 0 := fun t ht => by rw [← hd, ← mul_assoc, hTy t ht, zero_mul]
  refine ⟨k, ⟨f (Submodule.Quotient.mk 1) * d, by rw [← hd, hy, mul_assoc]⟩, hg, fun b hb => ?_⟩
  have hTkb : ∀ t ∈ T, t * (k * b) = 0 := fun t ht => by rw [← mul_assoc, hTk t ht, zero_mul]
  obtain ⟨c, hc⟩ := exists_mul_eq hE ι g (lann_eq hTmax hb hTkb)
  exact ⟨c, hc⟩

end CogenSocle

variable {R : Type u} [Ring R]

/-- **T_100267** (Kasch, *Modules and Rings*, Ch. 12, Ex. 9(a)): if `R_R` is a cogenerator, the
left socle of `R` is essential as a left ideal. -/
@[dart_ring_theorem]
theorem T_100267 : P_102.{u}.right R → P_101.left R := by
  intro h
  -- every nonzero `x` has a left multiple `k ≠ 0` with `R k` a minimal left ideal
  have key : ∀ x : R, x ≠ 0 → ∃ k : R, (∃ e, k = e * x) ∧ k ≠ 0 ∧
      ∀ b : R, b * k ≠ 0 → ∃ c, c * (b * k) = k := by
    intro x hx
    obtain ⟨k, ⟨e, he⟩, hk, hmin⟩ :=
      CogenSocle.exists_minimal (A := Rᵐᵒᵖ) h (x := MulOpposite.op x) (by simpa using hx)
    refine ⟨k.unop, ⟨e.unop, by rw [he]; rfl⟩, by simpa using hk, fun b hb => ?_⟩
    obtain ⟨c, hc⟩ := hmin (MulOpposite.op b) (by
      intro h0; apply hb; simpa using congrArg MulOpposite.unop h0)
    exact ⟨c.unop, by simpa using congrArg MulOpposite.unop hc⟩
  intro K hK
  obtain ⟨x, hxK, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  obtain ⟨k, ⟨e, rfl⟩, hk, hmin⟩ := key x hx
  have hatom : IsAtom (Ideal.span {e * x}) := by
    refine ⟨by simpa [Ideal.span_singleton_eq_bot] using hk, fun J hJ => ?_⟩
    by_contra hJ0
    obtain ⟨z, hzJ, hz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ0
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp (hJ.le hzJ)
    obtain ⟨c, hc⟩ := hmin b hz
    apply hJ.ne
    refine le_antisymm hJ.le ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    rw [← hc]
    exact J.mul_mem_left c hzJ
  have hle : Ideal.span {e * x} ≤ Ring.socle R := by
    rw [socle_eq_sSup_atoms]
    exact le_sSup hatom
  intro hbot
  apply hk
  have : e * x ∈ Ring.socle R ⊓ K :=
    ⟨hle (Ideal.subset_span rfl), by simpa using K.smul_mem e hxK⟩
  rw [hbot] at this
  exact this

/-- The mirror of T_100267 (same proof on `Rᵐᵒᵖ`): if `_R R` is a cogenerator, the right socle is
essential as a right ideal.  This is why `T_100267/LOG.yaml` records `symmetric: false`. -/
theorem T_100267_mirror : P_102.{u}.left R → P_101.right R := fun h =>
  T_100267 (R := Rᵐᵒᵖ) (RingProperty.right_op_of_left R h)

end DartLean
