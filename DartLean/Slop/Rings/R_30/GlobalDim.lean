module

public import DartLean.Slop.Dimension.GlobalDimensionBounds
public import DartLean.Slop.Rings.R_30.Def
public import DartLean.Slop.Framework.ZMod
public import TauCeti.Algebra.Module.Projective.Complement

@[expose] public section

universe u

open CategoryTheory

namespace DartLean

/-! # `DIM_000004` (global dimension) for `RING_000030`

`R_30 = [[ℤ, ℤ/(2)], [0, ℤ/(2)]]` has global dimension `2` on **both** sides.

The general formula for a triangular ring `T = [[A, N], [0, B]]` is
`l.gl.dim T ≤ max (gl.dim A) (gl.dim B + pd_A N + 1)` (Auslander–Reiten–Smalø, *Representation
Theory of Artin Algebras*, III.2), which here reads `max 1 (0 + 1 + 1) = 2` on the left, and
`max 0 (1 + 0 + 1) = 2` on the right (the right-hand computation is the same formula for
`R_30ᵐᵒᵖ ≅ [[ℤ/(2), ℤ/(2)], [0, ℤ]]`).  Rather than developing the general theorem, this file
runs the two computations directly through
`DartLean/Slop/Dimension/GlobalDimensionBounds.lean`:

* upper bound — `globalDimension_le_succ_of_forall_ideal` (Auslander's reduction to cyclic
  modules) reduces `gl.dim ≤ 2` to *every one-sided ideal has projective dimension `≤ 1`*, and
  the one-sided ideals of `R_30` are classified below;
* lower bound — `two_le_globalDimension_of_not_projective_ideal`: a single non-projective
  one-sided ideal.  On the left it is `J = [[0, ℤ/(2)], [0, 0]]` and on the right it is
  `2·[[ℤ, 0], [0, 0]]`.
-/

namespace R_30

/-! ## Componentwise API for `R_30`

Every element is `mk α β ν = [[α, ν], [0, β]]`; `aHom` and `bHom` read off the two diagonal
entries (both are ring homomorphisms) and `entry` (from `Def.lean`) reads off `ν`. -/

/-- The upper-left entry `[[α, ν], [0, β]] ↦ α`, a ring homomorphism `R_30 →+* ℤ`. -/
def aHom : R_30 →+* ℤ :=
  (RingHom.fst ℤ (ZMod 2)).comp
    (TrivSqZeroExt.fstRingHom (ℤ × ZMod 2) (TriBimod ℤ (ZMod 2) R_30N))

/-- The lower-right entry `[[α, ν], [0, β]] ↦ β`, a ring homomorphism `R_30 →+* ℤ/(2)`. -/
def bHom : R_30 →+* ZMod 2 :=
  (RingHom.snd ℤ (ZMod 2)).comp
    (TrivSqZeroExt.fstRingHom (ℤ × ZMod 2) (TriBimod ℤ (ZMod 2) R_30N))

@[simp] theorem aHom_mk (α : ℤ) (β ν : ZMod 2) : aHom (mk α β ν) = α := by
  change (TrivSqZeroExt.fst (mk α β ν)).1 = α
  rw [fst_mk]

@[simp] theorem bHom_mk (α : ℤ) (β ν : ZMod 2) : bHom (mk α β ν) = β := by
  change (TrivSqZeroExt.fst (mk α β ν)).2 = β
  rw [fst_mk]

theorem eq_mk (p : R_30) : p = mk (aHom p) (bHom p) p.entry := (mk_fst_entry p).symm

theorem ext' {p q : R_30} (h₁ : aHom p = aHom q) (h₂ : bHom p = bHom q)
    (h₃ : p.entry = q.entry) : p = q := by
  rw [eq_mk p, eq_mk q, h₁, h₂, h₃]

@[simp] theorem entry_add (p q : R_30) : (p + q).entry = p.entry + q.entry := by
  obtain ⟨α, β, ν, rfl⟩ := exists_mk p
  obtain ⟨α', β', ν', rfl⟩ := exists_mk q
  rw [mk_add_mk, entry_mk, entry_mk, entry_mk]

@[simp] theorem entry_mul (p q : R_30) :
    (p * q).entry = (aHom p : ZMod 2) * q.entry + p.entry * bHom q := by
  obtain ⟨α, β, ν, rfl⟩ := exists_mk p
  obtain ⟨α', β', ν', rfl⟩ := exists_mk q
  rw [mk_mul_mk, entry_mk, entry_mk, entry_mk, aHom_mk, bHom_mk]

@[simp] theorem entry_zero : (0 : R_30).entry = 0 := by
  rw [← mk_zero, entry_mk]

@[simp] theorem entry_one : (1 : R_30).entry = 0 := by
  rw [← mk_one, entry_mk]

@[simp] theorem entry_neg (p : R_30) : (-p).entry = -p.entry := by
  have := entry_add p (-p)
  rw [add_neg_cancel, entry_zero] at this
  linear_combination (norm := ring_nf) -this

@[simp] theorem entry_sub (p q : R_30) : (p - q).entry = p.entry - q.entry := by
  rw [sub_eq_add_neg, entry_add, entry_neg, sub_eq_add_neg]

theorem eq_zero_iff {p : R_30} : p = 0 ↔ aHom p = 0 ∧ bHom p = 0 ∧ p.entry = 0 := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h₁, h₂, h₃⟩
    exact ext' (by simpa using h₁) (by simpa using h₂) (by simpa using h₃)

/-- Every element of `ℤ/(2)` is the reduction of an integer. -/
theorem exists_intCast (ν : ZMod 2) : ∃ c : ℤ, (c : ZMod 2) = ν := by
  rcases DartLean.SemiArtinianCompletion.zmod2_cases ν with rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩

/-! ## The three basic elements -/

/-- `e = [[1, 0], [0, 0]]`. -/
def elemE : R_30 := mk 1 0 0
/-- `f = [[0, 0], [0, 1]]`. -/
def elemF : R_30 := mk 0 1 0
/-- `[[0, ν], [0, 0]]`. -/
def off (ν : ZMod 2) : R_30 := mk 0 0 ν

@[simp] theorem aHom_off (ν : ZMod 2) : aHom (off ν) = 0 := by simp [off]
@[simp] theorem bHom_off (ν : ZMod 2) : bHom (off ν) = 0 := by simp [off]
@[simp] theorem entry_off (ν : ZMod 2) : (off ν).entry = ν := by simp [off]

@[simp] theorem off_zero : off 0 = 0 := by simp [off]

theorem off_ne_zero : off 1 ≠ 0 := by
  intro h
  rw [off, ← mk_zero] at h
  simpa using (mk_eq_mk_iff.mp h).2.2

/-- `x * f = [[0, ν], [0, β]]`: right multiplication by `f` kills the `ℤ`-entry. -/
theorem mul_elemF (p : R_30) : p * elemF = mk 0 (bHom p) p.entry := by
  obtain ⟨α, β, ν, rfl⟩ := exists_mk p
  rw [elemF, mk_mul_mk]
  simp

/-- `x * e = [[α, 0], [0, 0]]`. -/
theorem mul_elemE (p : R_30) : p * elemE = mk (aHom p) 0 0 := by
  obtain ⟨α, β, ν, rfl⟩ := exists_mk p
  rw [elemE, mk_mul_mk]
  simp

/-- `x * [[0, 1], [0, 0]] = [[0, α mod 2], [0, 0]]`. -/
theorem mul_off (p : R_30) (ν : ZMod 2) : p * off ν = off ((aHom p : ZMod 2) * ν) := by
  obtain ⟨α, β, ν', rfl⟩ := exists_mk p
  rw [off, off, mk_mul_mk]
  simp

/-- `x * [[k, 0], [0, 0]] = [[α k, 0], [0, 0]]`. -/
theorem mul_mk_k (p : R_30) (k : ℤ) : p * mk k 0 0 = mk (aHom p * k) 0 0 := by
  obtain ⟨α, β, ν, rfl⟩ := exists_mk p
  rw [mk_mul_mk]
  simp

/-! ## The left ideals used below

`Ideal R_30` means *left* ideal.  All of these are cut out by conditions on the two diagonal
entries, which are ring homomorphisms, so membership is preserved by left multiplication. -/

/-- `Tf = [[0, ℤ/(2)], [0, ℤ/(2)]]`: the elements with zero `ℤ`-entry. -/
def lTf : Ideal R_30 where
  carrier := {p | aHom p = 0}
  add_mem' := by
    intro p q hp hq
    simp only [Set.mem_ofPred_eq] at *
    rw [map_add, hp, hq, add_zero]
  zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]
  smul_mem' := by
    intro c p hp
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at *
    rw [map_mul, hp, mul_zero]

@[simp] theorem mem_lTf {p : R_30} : p ∈ lTf ↔ aHom p = 0 := Iff.rfl

/-- `Te = [[ℤ, 0], [0, 0]]`: the elements with `β = ν = 0`. -/
def lTe : Ideal R_30 where
  carrier := {p | bHom p = 0 ∧ p.entry = 0}
  add_mem' := by
    intro p q hp hq
    simp only [Set.mem_ofPred_eq] at *
    exact ⟨by rw [map_add, hp.1, hq.1, add_zero], by rw [entry_add, hp.2, hq.2, add_zero]⟩
  zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero, entry_zero, and_self]
  smul_mem' := by
    intro c p hp
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at *
    exact ⟨by rw [map_mul, hp.1, mul_zero], by rw [entry_mul, hp.1, hp.2, mul_zero, mul_zero,
      add_zero]⟩

@[simp] theorem mem_lTe {p : R_30} : p ∈ lTe ↔ bHom p = 0 ∧ p.entry = 0 := Iff.rfl

/-- `J = [[0, ℤ/(2)], [0, 0]]`: the square-zero left ideal. -/
def lJ : Ideal R_30 where
  carrier := {p | aHom p = 0 ∧ bHom p = 0}
  add_mem' := by
    intro p q hp hq
    simp only [Set.mem_ofPred_eq] at *
    exact ⟨by rw [map_add, hp.1, hq.1, add_zero], by rw [map_add, hp.2, hq.2, add_zero]⟩
  zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero, and_self]
  smul_mem' := by
    intro c p hp
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at *
    exact ⟨by rw [map_mul, hp.1, mul_zero], by rw [map_mul, hp.2, mul_zero]⟩

@[simp] theorem mem_lJ {p : R_30} : p ∈ lJ ↔ aHom p = 0 ∧ bHom p = 0 := Iff.rfl

theorem off_mem_lJ (ν : ZMod 2) : off ν ∈ lJ := ⟨aHom_off ν, bHom_off ν⟩

/-- The left ideal `{p | k ∣ α}`. -/
def lDvd (k : ℤ) : Ideal R_30 where
  carrier := {p | k ∣ aHom p}
  add_mem' := by
    intro p q hp hq
    simp only [Set.mem_ofPred_eq, map_add] at *
    exact dvd_add hp hq
  zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero, dvd_zero]
  smul_mem' := by
    intro c p hp
    simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at *
    exact Dvd.dvd.mul_left hp _

@[simp] theorem mem_lDvd {k : ℤ} {p : R_30} : p ∈ lDvd k ↔ k ∣ aHom p := Iff.rfl

/-- The left ideal `{p | α * k = 0}` — the annihilator of `[[k, 0], [0, 0]]`. -/
def lAnn (k : ℤ) : Ideal R_30 where
  carrier := {p | aHom p * k = 0}
  add_mem' := by
    intro p q hp hq
    simp only [Set.mem_ofPred_eq, map_add, add_mul] at *
    rw [hp, hq, add_zero]
  zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero, zero_mul]
  smul_mem' := by
    intro c p hp
    simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at *
    rw [mul_assoc, hp, mul_zero]

@[simp] theorem mem_lAnn {k : ℤ} {p : R_30} : p ∈ lAnn k ↔ aHom p * k = 0 := Iff.rfl

/-! ## Right multiplication as a linear map -/

/-- Right multiplication by `g`, an endomorphism of `R_30` as a left module over itself. -/
def mulRight (g : R_30) : R_30 →ₗ[R_30] R_30 where
  toFun x := x * g
  map_add' x y := add_mul x y g
  map_smul' c x := by simp [smul_eq_mul, mul_assoc]

@[simp] theorem mulRight_apply (g x : R_30) : mulRight g x = x * g := rfl

/-! ## Projectivity of the basic left ideals -/

theorem lTf_projective : Module.Projective R_30 lTf := by
  refine projective_of_retract₂ lTf elemF 0 (by simp [elemF]) (zero_mem _)
    (LinearMap.prod lTf.subtype 0) ?_
  intro m
  simp only [LinearMap.prod_apply, Function.prod, LinearMap.zero_apply, mul_zero, add_zero,
    Submodule.subtype_apply]
  rw [mul_elemF]
  conv_rhs => rw [eq_mk (m : R_30)]
  rw [(mem_lTf.mp m.property)]

theorem lTe_projective : Module.Projective R_30 lTe := by
  refine projective_of_retract₂ lTe elemE 0 (by simp [elemE]) (zero_mem _)
    (LinearMap.prod lTe.subtype 0) ?_
  intro m
  simp only [LinearMap.prod_apply, Function.prod, LinearMap.zero_apply, mul_zero, add_zero,
    Submodule.subtype_apply]
  rw [mul_elemE]
  conv_rhs => rw [eq_mk (m : R_30)]
  rw [(mem_lTe.mp m.property).1, (mem_lTe.mp m.property).2]

/-- `{p | k ∣ α}` is the range of `x ↦ x * [[k, 1], [0, 0]]`. -/
theorem mulRight_range (k : ℤ) : LinearMap.range (mulRight (mk k 1 0)) = lDvd k := by
  ext p
  simp only [LinearMap.mem_range, mulRight_apply, mem_lDvd]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨α, β, ν, rfl⟩ := exists_mk x
    rw [mk_mul_mk, aHom_mk]
    exact ⟨α, by ring⟩
  · rintro ⟨c, hc⟩
    refine ⟨mk c (bHom p) p.entry, ?_⟩
    rw [mk_mul_mk]
    refine ext' ?_ ?_ ?_ <;> simp [hc, mul_comm]

/-- For `k ≠ 0`, `{p | k ∣ α}` is free of rank one: it is the range of the injective map
`x ↦ x * [[k, 1], [0, 0]]`. -/
theorem mulRight_injective {k : ℤ} (hk : k ≠ 0) :
    Function.Injective (mulRight (mk k 1 0)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨α, β, ν, rfl⟩ := exists_mk x
  rw [mulRight_apply, mk_mul_mk, ← mk_zero] at hx
  obtain ⟨h1, h2, h3⟩ := mk_eq_mk_iff.mp hx
  have hα : α = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · exact h
    · exact absurd h hk
  rw [← mk_zero]
  exact mk_eq_mk_iff.mpr ⟨hα, by simpa using h2, by simpa using h3⟩

/-- For `k ≠ 0`, `{p | k ∣ α}` is free of rank one. -/
theorem lDvd_projective {k : ℤ} (hk : k ≠ 0) : Module.Projective R_30 (lDvd k) :=
  projective_of_linearEquiv
    ((LinearEquiv.ofInjective (mulRight (mk k 1 0)) (mulRight_injective hk)).trans
      (LinearEquiv.ofEq _ _ (mulRight_range k)))

theorem lDvd_zero_eq : lDvd 0 = lTf := by
  ext p
  simp [zero_dvd_iff]

theorem lDvd_projective' (k : ℤ) : Module.Projective R_30 (lDvd k) := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [lDvd_zero_eq]; exact lTf_projective
  · exact lDvd_projective hk

theorem lAnn_zero_eq : lAnn 0 = ⊤ := by
  ext p
  simp

theorem lAnn_eq {k : ℤ} (hk : k ≠ 0) : lAnn k = lTf := by
  ext p
  simp only [mem_lAnn, mem_lTf, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_right hk, fun h ↦ Or.inl h⟩

theorem lAnn_projective (k : ℤ) : Module.Projective R_30 (lAnn k) := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [lAnn_zero_eq]
    exact Module.Projective.of_isCompl isCompl_bot_top.symm
  · rw [lAnn_eq hk]
    exact lTf_projective

/-! ## The lower bound: `J` is not projective

`J ≅ ℤ/(2)` as a left `R_30`-module, and any lift of the identity along the epimorphism
`R_30 ↠ J`, `x ↦ x·[[0, 1], [0, 0]]`, would have to send the generator to a `2`-torsion element
of `R_30`, i.e. to an element with zero `ℤ`-entry — but such an element is killed by the
epimorphism. -/

/-- The epimorphism `R_30 ↠ J`, `x ↦ x · [[0, 1], [0, 0]]`. -/
def toJ : R_30 →ₗ[R_30] lJ where
  toFun x := ⟨x * off 1, by rw [mul_off]; exact off_mem_lJ _⟩
  map_add' x y := by apply Subtype.ext; simp [add_mul]
  map_smul' c x := by apply Subtype.ext; simp [mul_assoc]

theorem toJ_surjective : Function.Surjective toJ := by
  intro m
  obtain ⟨c, hc⟩ := exists_intCast m.val.entry
  refine ⟨mk c 0 0, ?_⟩
  apply Subtype.ext
  change mk c 0 0 * off 1 = (m : R_30)
  rw [mul_off, aHom_mk, mul_one, off, eq_mk (m : R_30), (mem_lJ.mp m.property).1, (mem_lJ.mp m.property).2, hc]

/-- **`J` is not a projective left ideal**, so `R_30` is not left hereditary. -/
theorem lJ_not_projective : ¬ Module.Projective R_30 lJ := by
  intro hproj
  obtain ⟨i, hi⟩ := (Module.Projective.iff_split_of_projective toJ toJ_surjective).mp hproj
  set g : lJ := ⟨off 1, off_mem_lJ 1⟩ with hg
  have hg2 : g + g = 0 := by
    apply Subtype.ext
    change off 1 + off 1 = (0 : R_30)
    rw [off, mk_add_mk, ← mk_zero]
    exact mk_eq_mk_iff.mpr ⟨by norm_num, by decide, by decide⟩
  have ht : i g + i g = 0 := by rw [← map_add, hg2, map_zero]
  have ha : aHom (i g) = 0 := by
    have := congrArg aHom ht
    rw [map_add, map_zero] at this
    omega
  have hfin : toJ (i g) = g := congrFun (congrArg (fun t : lJ →ₗ[R_30] lJ ↦ (t : lJ → lJ)) hi) g
  have : (g : R_30) = 0 := by
    rw [← hfin]
    change i g * off 1 = 0
    rw [mul_off, ha]
    simp
  exact off_ne_zero this

/-! ## The upper bound: every left ideal has projective dimension `≤ 1`

Let `I` be a left ideal, `k` a generator of the ideal `{α : ∃ p ∈ I, aHom p = α}` of `ℤ` and
`p₀ ∈ I` with `aHom p₀ = k`.  There are three cases.

* `f ∈ I`.  Then `Tf ⊆ I` and `I = {p | k ∣ α}`, which is free of rank one (`k ≠ 0`) or equal to
  `Tf` (`k = 0`); either way `I` is projective.
* `f ∉ I` and `[[0, 1], [0, 0]] ∈ I`.  Then `I` is generated by `[[k, 0], [0, 0]]` and
  `[[0, 1], [0, 0]]`, with relation module `lAnn k × {p | 2 ∣ α}` — both projective.  This is the
  only case with `pd I = 1`, and it is what makes `gl.dim R_30 = 2`.
* `f ∉ I` and `[[0, 1], [0, 0]] ∉ I`.  Then `I ∩ Tf = 0`, so `I ≅ Te` (or `I = 0`), projective. -/

theorem elemF_mul (p : R_30) : elemF * p = mk 0 (bHom p) 0 := by
  obtain ⟨α, β, ν, rfl⟩ := exists_mk p
  rw [elemF, mk_mul_mk]
  simp

theorem eq_mk_of_aHom_eq_zero {q : R_30} (h : aHom q = 0) : q = mk 0 (bHom q) q.entry := by
  conv_lhs => rw [eq_mk q]
  rw [h]

theorem sub_mul_elemF (p : R_30) : p - p * elemF = mk (aHom p) 0 0 := by
  refine ext' ?_ ?_ ?_ <;> simp [elemF]

/-- The ideal of `ℤ` swept out by the upper-left entries of a left ideal of `R_30`. -/
def zEntries (I : Ideal R_30) : Ideal ℤ where
  carrier := {c | ∃ p ∈ I, aHom p = c}
  add_mem' := by
    rintro c d ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    exact ⟨p + q, I.add_mem hp hq, map_add _ _ _⟩
  zero_mem' := ⟨0, I.zero_mem, map_zero _⟩
  smul_mem' := by
    rintro c d ⟨p, hp, rfl⟩
    exact ⟨mk c 0 0 * p, I.smul_mem _ hp, by rw [map_mul, aHom_mk]; rfl⟩

/-- **Every left ideal of `R_30` has projective dimension at most `1`.** -/
theorem lIdeal_hasProjectiveDimensionLE_one (I : Ideal R_30) :
    HasProjectiveDimensionLE (ModuleCat.of R_30 I) 1 := by
  obtain ⟨k, hk⟩ := (IsPrincipalIdealRing.principal (zEntries I)).principal
  have hdvd : ∀ p ∈ I, k ∣ aHom p := by
    intro p hp
    have hm : aHom p ∈ zEntries I := ⟨p, hp, rfl⟩
    rw [hk, Ideal.mem_span_singleton] at hm
    exact hm
  obtain ⟨p₀, hp₀I, hp₀⟩ : ∃ p ∈ I, aHom p = k := by
    have hm : k ∈ zEntries I := by rw [hk]; exact Ideal.mem_span_singleton_self k
    exact hm
  by_cases hf : elemF ∈ I
  · -- `f ∈ I`: `I = {p | k ∣ α}`, projective
    have hTf : ∀ q : R_30, aHom q = 0 → q ∈ I := by
      intro q hq
      have hq' : q * elemF ∈ I := I.smul_mem q hf
      rwa [mul_elemF, ← eq_mk_of_aHom_eq_zero hq] at hq'
    have hk0 : mk k 0 0 ∈ I := by
      have h1 : p₀ * elemF ∈ I := I.smul_mem p₀ hf
      have h2 := I.sub_mem hp₀I h1
      rwa [sub_mul_elemF p₀, hp₀] at h2
    have hI : I = lDvd k := by
      refine le_antisymm (fun p hp ↦ hdvd p hp) (fun p hp ↦ ?_)
      obtain ⟨c, hc⟩ := mem_lDvd.mp hp
      have h1 : mk c 0 0 * mk k 0 0 ∈ I := I.smul_mem _ hk0
      rw [mul_mk_k, aHom_mk] at h1
      have h2 : p - mk (c * k) 0 0 ∈ I := by
        refine hTf _ ?_
        rw [map_sub, aHom_mk, hc]
        ring
      have h3 := I.add_mem h2 h1
      rwa [sub_add_cancel] at h3
    rw [hI]
    have := lDvd_projective' k
    exact hasProjectiveDimensionLE_one_of_projective _
  · -- `f ∉ I`: every element of `I` has zero lower-right entry
    have hb : ∀ p ∈ I, bHom p = 0 := by
      intro p hp
      by_contra hbp
      refine hf ?_
      have h1 : elemF * p ∈ I := I.smul_mem _ hp
      rwa [elemF_mul, DartLean.NielsenACCP.zmod2_eq_one hbp, ← elemF] at h1
    have hp₀b : bHom p₀ = 0 := hb p₀ hp₀I
    by_cases hoff : off 1 ∈ I
    · -- `[[0, 1], [0, 0]] ∈ I`: two generators, relation module `lAnn k × lDvd 2`
      have hoffall : ∀ ν : ZMod 2, off ν ∈ I := by
        intro ν
        rcases DartLean.SemiArtinianCompletion.zmod2_cases ν with rfl | rfl
        · rw [off_zero]; exact I.zero_mem
        · exact hoff
      have hk0 : mk k 0 0 ∈ I := by
        have h2 := I.sub_mem hp₀I (hoffall p₀.entry)
        have h3 : p₀ - off p₀.entry = mk k 0 0 := by
          refine ext' ?_ ?_ ?_ <;> simp [hp₀, hp₀b]
        rwa [h3] at h2
      set ψ₀ : R_30 × R_30 →ₗ[R_30] R_30 :=
        LinearMap.coprod (mulRight (mk k 0 0)) (mulRight (off 1)) with hψ₀
      have hmem : ∀ z : R_30 × R_30, ψ₀ z ∈ I := by
        rintro ⟨x, y⟩
        exact I.add_mem (I.smul_mem x hk0) (I.smul_mem y hoff)
      have hval : ∀ z : R_30 × R_30, ψ₀ z = mk (aHom z.1 * k) 0 ((aHom z.2 : ZMod 2)) := by
        rintro ⟨x, y⟩
        change x * mk k 0 0 + y * off 1 = _
        rw [mul_mk_k, mul_off, mul_one, off, mk_add_mk]
        norm_num
      set ψ : R_30 × R_30 →ₗ[R_30] I := LinearMap.codRestrict I ψ₀ hmem with hψ
      have hsurj : Function.Surjective ψ := by
        intro m
        obtain ⟨c, hc⟩ := hdvd (m : R_30) m.property
        obtain ⟨d, hd⟩ := exists_intCast (m : R_30).entry
        refine ⟨(mk c 0 0, mk d 0 0), ?_⟩
        apply Subtype.ext
        change ψ₀ (mk c 0 0, mk d 0 0) = (m : R_30)
        rw [hval]
        refine ext' ?_ ?_ ?_ <;> simp [hc, hd, hb (m : R_30) m.property, mul_comm]
      set i : (lAnn k) × R_30 →ₗ[R_30] R_30 × R_30 :=
        LinearMap.prodMap (lAnn k).subtype (mulRight (mk 2 1 0)) with hi
      have hinj : Function.Injective i := by
        rintro ⟨u, v⟩ ⟨u', v'⟩ h
        obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ h
        have hv : v = v' := mulRight_injective (by norm_num) h2
        exact Prod.ext (Subtype.ext h1) hv
      have hex : Function.Exact i ψ := by
        rintro ⟨x, y⟩
        constructor
        · intro hz
          have hz' : ψ₀ (x, y) = 0 := congrArg Subtype.val hz
          rw [hval] at hz'
          rw [← mk_zero] at hz'
          obtain ⟨e1, -, e3⟩ := mk_eq_mk_iff.mp hz'
          have hy : y ∈ lDvd 2 := by
            rw [mem_lDvd]
            have : ((aHom y : ZMod 2)) = 0 := e3
            exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp this
          rw [← mulRight_range 2] at hy
          obtain ⟨v, hv⟩ := hy
          exact ⟨(⟨x, by simpa using e1⟩, v), Prod.ext rfl hv⟩
        · rintro ⟨z, hz⟩
          rw [← hz]
          apply Subtype.ext
          change ψ₀ (i z) = (0 : R_30)
          rw [hval]
          have h1 : aHom ((i z).1) * k = 0 := by
            have : (i z).1 = (z.1 : R_30) := rfl
            rw [this]
            exact mem_lAnn.mp z.1.property
          have h2 : ((aHom ((i z).2) : ZMod 2)) = 0 := by
            have hz2 : (i z).2 = z.2 * mk 2 1 0 := rfl
            rw [hz2, map_mul, aHom_mk, Int.cast_mul,
              show ((2 : ℤ) : ZMod 2) = 0 from by decide, mul_zero]
          rw [h1, h2, mk_zero]
      have := lAnn_projective k
      have : Module.Projective R_30 ((lAnn k) × R_30) := projective_prod
      exact hasProjectiveDimensionLE_one_of_exact i ψ hex hinj hsurj
    · -- `[[0, 1], [0, 0]] ∉ I`: `I ∩ Tf = 0`
      have hint : ∀ p ∈ I, aHom p = 0 → p = 0 := by
        intro p hp ha
        have hbp := hb p hp
        rcases DartLean.SemiArtinianCompletion.zmod2_cases p.entry with h | h
        · exact eq_zero_iff.mpr ⟨ha, hbp, h⟩
        · exfalso
          refine hoff ?_
          have hpe : p = off 1 := by
            conv_lhs => rw [eq_mk p]
            rw [ha, hbp, h]
            rfl
          rwa [← hpe]
      rcases eq_or_ne k 0 with rfl | hk0
      · have hI : I = ⊥ := by
          refine le_antisymm (fun p hp ↦ ?_) bot_le
          have := hdvd p hp
          rw [zero_dvd_iff] at this
          exact Submodule.mem_bot _ |>.mpr (hint p hp this)
        rw [hI]
        have := Module.Projective.of_isCompl (R := R_30) (M := R_30) (T := ⊥) (T' := ⊤)
          isCompl_bot_top
        exact hasProjectiveDimensionLE_one_of_projective _
      · set φ : (lTe : Submodule R_30 R_30) →ₗ[R_30] R_30 :=
          (mulRight p₀).comp lTe.subtype with hφ
        have hφval : ∀ u : lTe, φ u = (u : R_30) * p₀ := fun _ ↦ rfl
        have hinj : Function.Injective φ := by
          rw [injective_iff_map_eq_zero]
          intro u hu
          rw [hφval] at hu
          have ha : aHom (u : R_30) * k = 0 := by
            rw [← hp₀, ← map_mul, hu, map_zero]
          have ha0 : aHom (u : R_30) = 0 := by
            rcases mul_eq_zero.mp ha with h | h
            · exact h
            · exact absurd h hk0
          exact Subtype.ext (eq_zero_iff.mpr ⟨ha0, (mem_lTe.mp u.property).1, (mem_lTe.mp u.property).2⟩)
        have hrange : LinearMap.range φ = I := by
          refine le_antisymm ?_ ?_
          · rintro _ ⟨u, rfl⟩
            rw [hφval]
            exact I.smul_mem _ hp₀I
          · intro p hp
            obtain ⟨c, hc⟩ := hdvd p hp
            refine ⟨⟨mk c 0 0, by simp⟩, ?_⟩
            rw [hφval]
            have hdiff : p - mk c 0 0 * p₀ ∈ I :=
              I.sub_mem hp (I.smul_mem _ hp₀I)
            have hzero : aHom (p - mk c 0 0 * p₀) = 0 := by
              rw [map_sub, map_mul, aHom_mk, hp₀, hc]
              ring
            have := hint _ hdiff hzero
            rw [sub_eq_zero] at this
            exact this.symm
        have := lTe_projective
        have := projective_of_linearEquiv
          ((LinearEquiv.ofInjective φ hinj).trans (LinearEquiv.ofEq _ _ hrange))
        exact hasProjectiveDimensionLE_one_of_projective _

/-! ## The opposite ring `R_30ᵐᵒᵖ`

Right ideals of `R_30` are left ideals of `R_30ᵐᵒᵖ`, and `R_30ᵐᵒᵖ ≅ [[ℤ/(2), ℤ/(2)], [0, ℤ]]`.
The componentwise API is repeated here for the opposite ring; note that the two diagonal
entries are still *ring* homomorphisms because `ℤ` and `ℤ/(2)` are commutative. -/

/-- `[[α, ν], [0, β]]`, read in `R_30ᵐᵒᵖ`. -/
def mkop (α : ℤ) (β ν : ZMod 2) : R_30ᵐᵒᵖ := MulOpposite.op (mk α β ν)

/-- The upper-left entry, as a ring homomorphism `R_30ᵐᵒᵖ →+* ℤ`. -/
def aopHom : R_30ᵐᵒᵖ →+* ℤ where
  toFun x := aHom x.unop
  map_one' := by change aHom (1 : R_30) = 1; rw [map_one]
  map_mul' x y := by
    change aHom (y.unop * x.unop) = aHom x.unop * aHom y.unop
    rw [map_mul, mul_comm]
  map_zero' := by change aHom (0 : R_30) = 0; rw [map_zero]
  map_add' x y := by change aHom (x.unop + y.unop) = _; rw [map_add]

/-- The lower-right entry, as a ring homomorphism `R_30ᵐᵒᵖ →+* ℤ/(2)`. -/
def bopHom : R_30ᵐᵒᵖ →+* ZMod 2 where
  toFun x := bHom x.unop
  map_one' := by change bHom (1 : R_30) = 1; rw [map_one]
  map_mul' x y := by
    change bHom (y.unop * x.unop) = bHom x.unop * bHom y.unop
    rw [map_mul, mul_comm]
  map_zero' := by change bHom (0 : R_30) = 0; rw [map_zero]
  map_add' x y := by change bHom (x.unop + y.unop) = _; rw [map_add]

/-- The off-diagonal entry of an element of `R_30ᵐᵒᵖ`. -/
def entryop (x : R_30ᵐᵒᵖ) : ZMod 2 := (MulOpposite.unop x).entry

@[simp] theorem aopHom_mkop (α : ℤ) (β ν : ZMod 2) : aopHom (mkop α β ν) = α := aHom_mk α β ν
@[simp] theorem bopHom_mkop (α : ℤ) (β ν : ZMod 2) : bopHom (mkop α β ν) = β := bHom_mk α β ν
@[simp] theorem entryop_mkop (α : ℤ) (β ν : ZMod 2) : entryop (mkop α β ν) = ν := entry_mk α β ν

theorem eq_mkop (x : R_30ᵐᵒᵖ) : x = mkop (aopHom x) (bopHom x) (entryop x) :=
  congrArg MulOpposite.op (eq_mk x.unop)

theorem exists_mkop (x : R_30ᵐᵒᵖ) : ∃ (α : ℤ) (β ν : ZMod 2), x = mkop α β ν :=
  ⟨_, _, _, eq_mkop x⟩

theorem extop {x y : R_30ᵐᵒᵖ} (h₁ : aopHom x = aopHom y) (h₂ : bopHom x = bopHom y)
    (h₃ : entryop x = entryop y) : x = y := by
  rw [eq_mkop x, eq_mkop y, h₁, h₂, h₃]

theorem mkop_eq_mkop_iff {α α' : ℤ} {β β' ν ν' : ZMod 2} :
    mkop α β ν = mkop α' β' ν' ↔ α = α' ∧ β = β' ∧ ν = ν' := by
  rw [mkop, mkop, MulOpposite.op_inj]
  exact mk_eq_mk_iff

theorem mkop_mul_mkop (α α' : ℤ) (β β' ν ν' : ZMod 2) :
    mkop α β ν * mkop α' β' ν' = mkop (α' * α) (β' * β) ((α' : ZMod 2) * ν + ν' * β) := by
  rw [mkop, mkop, mkop, ← MulOpposite.op_mul, mk_mul_mk]

theorem mkop_add_mkop (α α' : ℤ) (β β' ν ν' : ZMod 2) :
    mkop α β ν + mkop α' β' ν' = mkop (α + α') (β + β') (ν + ν') := by
  rw [mkop, mkop, mkop, ← MulOpposite.op_add, mk_add_mk]

@[simp] theorem mkop_zero : mkop 0 0 0 = 0 := by rw [mkop, mk_zero]; rfl

@[simp] theorem entryop_add (x y : R_30ᵐᵒᵖ) : entryop (x + y) = entryop x + entryop y :=
  entry_add _ _

@[simp] theorem entryop_neg (x : R_30ᵐᵒᵖ) : entryop (-x) = -entryop x := entry_neg _

@[simp] theorem entryop_sub (x y : R_30ᵐᵒᵖ) : entryop (x - y) = entryop x - entryop y :=
  entry_sub _ _

@[simp] theorem entryop_zero : entryop (0 : R_30ᵐᵒᵖ) = 0 := entry_zero

theorem eq_zero_iff_op {x : R_30ᵐᵒᵖ} :
    x = 0 ↔ aopHom x = 0 ∧ bopHom x = 0 ∧ entryop x = 0 := by
  constructor
  · rintro rfl; exact ⟨map_zero _, map_zero _, entryop_zero⟩
  · rintro ⟨h₁, h₂, h₃⟩
    refine extop ?_ ?_ ?_ <;> simp [h₁, h₂, h₃]

/-- `e`, `f` and the off-diagonal elements, in `R_30ᵐᵒᵖ`. -/
def elemEop : R_30ᵐᵒᵖ := mkop 1 0 0
/-- `f = [[0, 0], [0, 1]]` in `R_30ᵐᵒᵖ`. -/
def elemFop : R_30ᵐᵒᵖ := mkop 0 1 0
/-- `[[0, ν], [0, 0]]` in `R_30ᵐᵒᵖ`. -/
def offop (ν : ZMod 2) : R_30ᵐᵒᵖ := mkop 0 0 ν

@[simp] theorem aopHom_offop (ν : ZMod 2) : aopHom (offop ν) = 0 := by simp [offop]
@[simp] theorem bopHom_offop (ν : ZMod 2) : bopHom (offop ν) = 0 := by simp [offop]
@[simp] theorem entryop_offop (ν : ZMod 2) : entryop (offop ν) = ν := by simp [offop]

@[simp] theorem offop_zero : offop 0 = 0 := by rw [offop, mkop_zero]

theorem offop_ne_zero : offop 1 ≠ 0 := by
  intro h
  rw [offop, ← mkop_zero, mkop_eq_mkop_iff] at h
  exact absurd h.2.2 (by decide)

/-- In `R_30ᵐᵒᵖ`, left multiplication by `e` is `m ↦ m·e` of `R_30`. -/
theorem elemEop_mul (x : R_30ᵐᵒᵖ) : elemEop * x = mkop (aopHom x) 0 0 := by
  obtain ⟨α, β, ν, rfl⟩ := exists_mkop x
  rw [elemEop, mkop_mul_mkop]
  simp

theorem elemFop_mul (x : R_30ᵐᵒᵖ) : elemFop * x = mkop 0 (bopHom x) (entryop x) := by
  obtain ⟨α, β, ν, rfl⟩ := exists_mkop x
  rw [elemFop, mkop_mul_mkop]
  simp

/-- `x * [[k, 0], [0, 0]]` in `R_30ᵐᵒᵖ`. -/
theorem mul_mkop_k (x : R_30ᵐᵒᵖ) (k : ℤ) :
    x * mkop k 0 0 = mkop (k * aopHom x) 0 ((k : ZMod 2) * entryop x) := by
  obtain ⟨α, β, ν, rfl⟩ := exists_mkop x
  rw [mkop_mul_mkop]
  simp

theorem mul_elemFop (x : R_30ᵐᵒᵖ) : x * elemFop = mkop 0 (bopHom x) 0 := by
  obtain ⟨α, β, ν, rfl⟩ := exists_mkop x
  rw [elemFop, mkop_mul_mkop]
  simp

theorem mul_offop (x : R_30ᵐᵒᵖ) (ν : ZMod 2) : x * offop ν = mkop 0 0 (ν * bopHom x) := by
  obtain ⟨α, β, ν', rfl⟩ := exists_mkop x
  rw [offop, mkop_mul_mkop]
  simp

/-- Multiplication by an element with zero `ℤ`-entry: the `(β, ν)` pair is scaled by `bopHom x`. -/
theorem mul_of_aopHom_eq_zero {m : R_30ᵐᵒᵖ} (hm : aopHom m = 0) (x : R_30ᵐᵒᵖ) :
    x * m = mkop 0 (bopHom m * bopHom x) (entryop m * bopHom x) := by
  obtain ⟨α, β, ν, rfl⟩ := exists_mkop x
  obtain ⟨α', β', ν', rfl⟩ := exists_mkop m
  rw [mkop_mul_mkop]
  simp only [aopHom_mkop] at hm
  subst hm
  simp

/-! ## Left ideals of `R_30ᵐᵒᵖ` (= right ideals of `R_30`) -/

/-- `x ↦ x * g` on `R_30ᵐᵒᵖ`. -/
def mulRightOp (g : R_30ᵐᵒᵖ) : R_30ᵐᵒᵖ →ₗ[R_30ᵐᵒᵖ] R_30ᵐᵒᵖ where
  toFun x := x * g
  map_add' x y := add_mul x y g
  map_smul' c x := by simp [smul_eq_mul, mul_assoc]

@[simp] theorem mulRightOp_apply (g x : R_30ᵐᵒᵖ) : mulRightOp g x = x * g := rfl

/-- `[[0, ν], [0, 0]] * x` in `R_30ᵐᵒᵖ`. -/
theorem offop_mul (ν : ZMod 2) (x : R_30ᵐᵒᵖ) :
    offop ν * x = mkop 0 0 ((aopHom x : ZMod 2) * ν) := by
  obtain ⟨α, β, ν', rfl⟩ := exists_mkop x
  rw [offop, mkop_mul_mkop]
  simp

/-- `Tf`, as a left ideal of `R_30ᵐᵒᵖ`: the elements with zero `ℤ`-entry. -/
def rTf : Ideal R_30ᵐᵒᵖ where
  carrier := {x | aopHom x = 0}
  add_mem' := by
    intro p q hp hq
    simp only [Set.mem_ofPred_eq] at *
    rw [map_add, hp, hq, add_zero]
  zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]
  smul_mem' := by
    intro c p hp
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at *
    rw [map_mul, hp, mul_zero]

@[simp] theorem mem_rTf {x : R_30ᵐᵒᵖ} : x ∈ rTf ↔ aopHom x = 0 := Iff.rfl

/-- The left ideal `{x | α * k = 0}` of `R_30ᵐᵒᵖ`. -/
def rAnn (k : ℤ) : Ideal R_30ᵐᵒᵖ where
  carrier := {x | aopHom x * k = 0}
  add_mem' := by
    intro p q hp hq
    simp only [Set.mem_ofPred_eq, map_add, add_mul] at *
    rw [hp, hq, add_zero]
  zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero, zero_mul]
  smul_mem' := by
    intro c p hp
    simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at *
    rw [mul_assoc, hp, mul_zero]

@[simp] theorem mem_rAnn {k : ℤ} {x : R_30ᵐᵒᵖ} : x ∈ rAnn k ↔ aopHom x * k = 0 := Iff.rfl

/-- The `ν`-coordinate of an element of `Tf ⊆ R_30ᵐᵒᵖ`, as a linear map: on `Tf` the module
structure is scalar multiplication by `bopHom`, so both coordinates are linear. -/
def coordN : (rTf : Submodule R_30ᵐᵒᵖ R_30ᵐᵒᵖ) →ₗ[R_30ᵐᵒᵖ] R_30ᵐᵒᵖ where
  toFun m := mkop 0 (entryop (m : R_30ᵐᵒᵖ)) 0
  map_add' x y := by
    simp only [Submodule.coe_add, entryop_add]
    rw [mkop_add_mkop]
    norm_num
  map_smul' c m := by
    have hm : aopHom (m : R_30ᵐᵒᵖ) = 0 := mem_rTf.mp m.property
    have h1 : ((c • m : rTf) : R_30ᵐᵒᵖ) = c * (m : R_30ᵐᵒᵖ) := rfl
    have h2 : aopHom (mkop 0 (entryop (m : R_30ᵐᵒᵖ)) 0) = 0 := by simp
    simp only [RingHom.id_apply, h1, smul_eq_mul]
    rw [mul_of_aopHom_eq_zero hm c, mul_of_aopHom_eq_zero h2 c]
    simp

@[simp] theorem coordN_apply (m : (rTf : Submodule R_30ᵐᵒᵖ R_30ᵐᵒᵖ)) :
    coordN m = mkop 0 (entryop (m : R_30ᵐᵒᵖ)) 0 := rfl

theorem rTf_projective : Module.Projective R_30ᵐᵒᵖ rTf := by
  refine projective_of_retract₂ rTf elemFop (offop 1) (by simp [elemFop]) (by simp [offop]) ?_ ?_
  · exact LinearMap.prod ((mulRightOp elemFop).comp rTf.subtype) coordN
  · intro m
    have hm : aopHom (m : R_30ᵐᵒᵖ) = 0 := mem_rTf.mp m.property
    simp only [LinearMap.prod_apply, Function.prod, LinearMap.coe_comp, Function.comp_apply,
      Submodule.subtype_apply, mulRightOp_apply, coordN_apply]
    rw [mul_elemFop, mul_elemFop, mul_offop]
    simp only [bopHom_mkop, mkop_add_mkop]
    conv_rhs => rw [eq_mkop (m : R_30ᵐᵒᵖ), hm]
    norm_num

/-- **Every submodule of `Tf ⊆ R_30ᵐᵒᵖ` is projective**: `Tf` is a semisimple module (two copies
of the simple module `ℤ/(2)`, on which `R_30ᵐᵒᵖ` acts through `bopHom`), so every submodule is a
direct summand of the projective module `Tf`. -/
theorem projective_of_le_rTf (X : Ideal R_30ᵐᵒᵖ) (hX : X ≤ rTf) :
    Module.Projective R_30ᵐᵒᵖ X := by
  have hXTf : ∀ m : X, aopHom (m : R_30ᵐᵒᵖ) = 0 := fun m ↦ mem_rTf.mp (hX m.property)
  by_cases hf : elemFop ∈ X
  · by_cases ho : offop 1 ∈ X
    · -- `X = Tf`
      have hXeq : X = rTf := by
        refine le_antisymm hX (fun m hm ↦ ?_)
        have hm0 : aopHom m = 0 := mem_rTf.mp hm
        have hmeq : m = mkop 0 (bopHom m) (entryop m) := by
          conv_lhs => rw [eq_mkop m]
          rw [hm0]
        rcases DartLean.SemiArtinianCompletion.zmod2_cases (bopHom m) with h1 | h1 <;>
          rcases DartLean.SemiArtinianCompletion.zmod2_cases (entryop m) with h2 | h2 <;>
          rw [hmeq, h1, h2]
        · rw [mkop_zero]; exact X.zero_mem
        · exact ho
        · exact hf
        · have := X.add_mem hf ho
          rwa [elemFop, offop, mkop_add_mkop] at this
      rw [hXeq]
      exact rTf_projective
    · -- `X = {0, f}`
      have hzero : ∀ m : X, entryop (m : R_30ᵐᵒᵖ) = 0 := by
        intro m
        by_contra h
        refine ho ?_
        have h1 := DartLean.NielsenACCP.zmod2_eq_one h
        rcases DartLean.SemiArtinianCompletion.zmod2_cases (bopHom (m : R_30ᵐᵒᵖ)) with h2 | h2
        · have : (m : R_30ᵐᵒᵖ) = offop 1 := by
            conv_lhs => rw [eq_mkop (m : R_30ᵐᵒᵖ), hXTf m, h1, h2]
            rfl
          rw [← this]
          exact m.property
        · have hsub := X.sub_mem m.property hf
          have : (m : R_30ᵐᵒᵖ) - elemFop = offop 1 := by
            refine extop ?_ ?_ ?_ <;> simp [elemFop, offop, hXTf m, h1, h2]
          rwa [this] at hsub
      refine projective_of_retract₂ X elemFop 0 hf (zero_mem _)
        (LinearMap.prod ((mulRightOp elemFop).comp X.subtype) 0) ?_
      intro m
      simp only [LinearMap.prod_apply, Function.prod, LinearMap.coe_comp, Function.comp_apply,
        Submodule.subtype_apply, mulRightOp_apply, LinearMap.zero_apply, zero_mul, add_zero]
      rw [mul_elemFop, mul_elemFop]
      simp only [bopHom_mkop]
      conv_rhs => rw [eq_mkop (m : R_30ᵐᵒᵖ), hXTf m, hzero m]
  · by_cases ho : offop 1 ∈ X
    · -- `X = {0, [[0,1],[0,0]]}`
      have hzero : ∀ m : X, bopHom (m : R_30ᵐᵒᵖ) = 0 := by
        intro m
        by_contra h
        refine hf ?_
        have h1 := DartLean.NielsenACCP.zmod2_eq_one h
        rcases DartLean.SemiArtinianCompletion.zmod2_cases (entryop (m : R_30ᵐᵒᵖ)) with h2 | h2
        · have : (m : R_30ᵐᵒᵖ) = elemFop := by
            conv_lhs => rw [eq_mkop (m : R_30ᵐᵒᵖ), hXTf m, h1, h2]
            rfl
          rw [← this]
          exact m.property
        · have hsub := X.sub_mem m.property ho
          have : (m : R_30ᵐᵒᵖ) - offop 1 = elemFop := by
            refine extop ?_ ?_ ?_ <;> simp [elemFop, offop, hXTf m, h1, h2]
          rwa [this] at hsub
      refine projective_of_retract₂ X (offop 1) 0 ho (zero_mem _)
        (LinearMap.prod (coordN.comp (Submodule.inclusion hX)) 0) ?_
      intro m
      simp only [LinearMap.prod_apply, Function.prod, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.zero_apply, zero_mul, add_zero, coordN_apply, Submodule.inclusion_apply]
      rw [mul_offop]
      simp only [bopHom_mkop, one_mul]
      conv_rhs => rw [eq_mkop (m : R_30ᵐᵒᵖ), hXTf m, hzero m]
    · by_cases hd : mkop 0 1 1 ∈ X
      · -- `X = {0, [[0,1],[0,1]]}`
        have hcoord : ∀ m : X, entryop (m : R_30ᵐᵒᵖ) = bopHom (m : R_30ᵐᵒᵖ) := by
          intro m
          rcases DartLean.SemiArtinianCompletion.zmod2_cases (bopHom (m : R_30ᵐᵒᵖ)) with h1 | h1 <;>
            rcases DartLean.SemiArtinianCompletion.zmod2_cases (entryop (m : R_30ᵐᵒᵖ)) with h2 | h2
          · rw [h1, h2]
          · exfalso
            refine ho ?_
            have : (m : R_30ᵐᵒᵖ) = offop 1 := by
              conv_lhs => rw [eq_mkop (m : R_30ᵐᵒᵖ), hXTf m, h1, h2]
              rfl
            rw [← this]; exact m.property
          · exfalso
            refine hf ?_
            have : (m : R_30ᵐᵒᵖ) = elemFop := by
              conv_lhs => rw [eq_mkop (m : R_30ᵐᵒᵖ), hXTf m, h1, h2]
              rfl
            rw [← this]; exact m.property
          · rw [h1, h2]
        refine projective_of_retract₂ X (mkop 0 1 1) 0 hd (zero_mem _)
          (LinearMap.prod ((mulRightOp elemFop).comp X.subtype) 0) ?_
        intro m
        simp only [LinearMap.prod_apply, Function.prod, LinearMap.coe_comp, Function.comp_apply,
          Submodule.subtype_apply, mulRightOp_apply, LinearMap.zero_apply, zero_mul, add_zero]
        rw [mul_elemFop, mkop_mul_mkop]
        conv_rhs => rw [eq_mkop (m : R_30ᵐᵒᵖ), hXTf m, hcoord m]
        norm_num
      · -- `X = 0`
        have hXeq : X = ⊥ := by
          refine le_antisymm (fun m hm ↦ ?_) bot_le
          have hm0 : aopHom m = 0 := mem_rTf.mp (hX hm)
          rcases DartLean.SemiArtinianCompletion.zmod2_cases (bopHom m) with h1 | h1 <;>
            rcases DartLean.SemiArtinianCompletion.zmod2_cases (entryop m) with h2 | h2
          · refine Submodule.mem_bot _ |>.mpr (eq_zero_iff_op.mpr ⟨hm0, h1, h2⟩)
          · exact absurd (by
              have : m = offop 1 := by
                conv_lhs => rw [eq_mkop m, hm0, h1, h2]
                rfl
              rwa [← this]) ho
          · exact absurd (by
              have : m = elemFop := by
                conv_lhs => rw [eq_mkop m, hm0, h1, h2]
                rfl
              rwa [← this]) hf
          · exact absurd (by
              have : m = mkop 0 1 1 := by
                conv_lhs => rw [eq_mkop m, hm0, h1, h2]
              rwa [← this]) hd
        rw [hXeq]
        exact Module.Projective.of_isCompl (R := R_30ᵐᵒᵖ) (M := R_30ᵐᵒᵖ) (T := ⊥) (T' := ⊤)
          isCompl_bot_top

theorem rAnn_zero_eq : rAnn 0 = ⊤ := by ext x; simp

theorem rAnn_eq {k : ℤ} (hk : k ≠ 0) : rAnn k = rTf := by
  ext x
  simp only [mem_rAnn, mem_rTf, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_right hk, fun h ↦ Or.inl h⟩

theorem rAnn_projective (k : ℤ) : Module.Projective R_30ᵐᵒᵖ (rAnn k) := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [rAnn_zero_eq]
    exact Module.Projective.of_isCompl (R := R_30ᵐᵒᵖ) (M := R_30ᵐᵒᵖ) (T := ⊤) (T' := ⊥)
      isCompl_bot_top.symm
  · rw [rAnn_eq hk]
    exact rTf_projective

/-! ## The right-hand lower bound

The right ideal `2·[[ℤ, 0], [0, 0]]` of `R_30` (a left ideal of `R_30ᵐᵒᵖ`) is not projective: a
splitting of `R_30ᵐᵒᵖ ↠ 2·e·R_30` would send the generator to some `t` with `α_t = 1`, but the
generator is killed by `[[0, 1], [0, 0]]` while `t` is not. -/

/-- `2·e·R_30`, as a left ideal of `R_30ᵐᵒᵖ`. -/
def rK : Ideal R_30ᵐᵒᵖ := LinearMap.range (mulRightOp (mkop 2 0 0))

/-- The epimorphism `R_30ᵐᵒᵖ ↠ 2·e·R_30`. -/
def toK : R_30ᵐᵒᵖ →ₗ[R_30ᵐᵒᵖ] rK :=
  LinearMap.codRestrict rK (mulRightOp (mkop 2 0 0)) fun x ↦ LinearMap.mem_range_self _ x

theorem toK_surjective : Function.Surjective toK := by
  rintro ⟨m, x, hx⟩
  exact ⟨x, Subtype.ext hx⟩

/-- **`2·e·R_30` is not a projective right ideal**, so `R_30` is not right hereditary. -/
theorem rK_not_projective : ¬ Module.Projective R_30ᵐᵒᵖ rK := by
  intro hproj
  obtain ⟨i, hi⟩ := (Module.Projective.iff_split_of_projective toK toK_surjective).mp hproj
  set g : rK := ⟨mkop 2 0 0, LinearMap.mem_range.mpr ⟨1, one_mul _⟩⟩ with hgdef
  have hfin : toK (i g) = g := congrFun (congrArg (fun t : rK →ₗ[R_30ᵐᵒᵖ] rK ↦ (t : rK → rK)) hi) g
  have h1 : i g * mkop 2 0 0 = mkop 2 0 0 := congrArg Subtype.val hfin
  have ha : aopHom (i g) = 1 := by
    have := congrArg aopHom h1
    rw [map_mul, aopHom_mkop] at this
    omega
  -- the generator is killed by `[[0, 1], [0, 0]]`
  have h2 : offop 1 • g = 0 := by
    apply Subtype.ext
    change offop 1 * mkop 2 0 0 = (0 : R_30ᵐᵒᵖ)
    rw [offop_mul, aopHom_mkop, ← mkop_zero]
    refine mkop_eq_mkop_iff.mpr ⟨rfl, rfl, ?_⟩
    rw [show ((2 : ℤ) : ZMod 2) = 0 from by decide, zero_mul]
  have h3 : offop 1 * i g = 0 := by
    have := congrArg i h2
    rw [map_smul, map_zero, smul_eq_mul] at this
    exact this
  rw [offop_mul, ha] at h3
  refine offop_ne_zero ?_
  rw [offop, ← h3]
  norm_num

/-! ## The right-hand upper bound

For a left ideal `I` of `R_30ᵐᵒᵖ` put `X = I ∩ Tf` and let `k` generate the ideal of upper-left
entries.  Then `I` is generated by `[[k, 0], [0, 0]]` together with `X`, the relation module is
`rAnn k` (via `u ↦ (u, -u·[[0, 1], [0, 0]]·[[k, 0], [0, 0]])`), and both `X` (a submodule of the
semisimple `Tf`) and `rAnn k` are projective.  Note that — unlike on the left — no case
distinction on `X` is needed here: this is the asymmetry between `pd_ℤ(ℤ/2) = 1` and
`pd_{ℤ/2}(ℤ/2) = 0`. -/

/-- The ideal of `ℤ` swept out by the upper-left entries of a left ideal of `R_30ᵐᵒᵖ`. -/
def zEntriesOp (I : Ideal R_30ᵐᵒᵖ) : Ideal ℤ where
  carrier := {c | ∃ p ∈ I, aopHom p = c}
  add_mem' := by
    rintro c d ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    exact ⟨p + q, I.add_mem hp hq, map_add _ _ _⟩
  zero_mem' := ⟨0, I.zero_mem, map_zero _⟩
  smul_mem' := by
    rintro c d ⟨p, hp, rfl⟩
    exact ⟨mkop c 0 0 * p, I.smul_mem _ hp, by rw [map_mul, aopHom_mkop]; rfl⟩

/-- **Every left ideal of `R_30ᵐᵒᵖ` (= right ideal of `R_30`) has projective dimension `≤ 1`.** -/
theorem rIdeal_hasProjectiveDimensionLE_one (I : Ideal R_30ᵐᵒᵖ) :
    HasProjectiveDimensionLE (ModuleCat.of R_30ᵐᵒᵖ I) 1 := by
  obtain ⟨k, hk⟩ := (IsPrincipalIdealRing.principal (zEntriesOp I)).principal
  have hdvd : ∀ p ∈ I, k ∣ aopHom p := by
    intro p hp
    have hm : aopHom p ∈ zEntriesOp I := ⟨p, hp, rfl⟩
    rw [hk, Ideal.mem_span_singleton] at hm
    exact hm
  obtain ⟨p₀, hp₀I, hp₀⟩ : ∃ p ∈ I, aopHom p = k := by
    have hm : k ∈ zEntriesOp I := by rw [hk]; exact Ideal.mem_span_singleton_self k
    exact hm
  have hg : mkop k 0 0 ∈ I := by
    have h := I.smul_mem elemEop hp₀I
    rwa [smul_eq_mul, elemEop_mul, hp₀] at h
  set X : Ideal R_30ᵐᵒᵖ := I ⊓ rTf with hXdef
  have hXI : X ≤ I := inf_le_left
  have hXTf : X ≤ rTf := inf_le_right
  have hXproj : Module.Projective R_30ᵐᵒᵖ X := projective_of_le_rTf X hXTf
  -- the presentation
  set ψ₀ : R_30ᵐᵒᵖ × X →ₗ[R_30ᵐᵒᵖ] R_30ᵐᵒᵖ :=
    LinearMap.coprod (mulRightOp (mkop k 0 0)) X.subtype with hψ₀
  have hval : ∀ z : R_30ᵐᵒᵖ × X,
      ψ₀ z = mkop (k * aopHom z.1) 0 ((k : ZMod 2) * entryop z.1) + (z.2 : R_30ᵐᵒᵖ) := by
    rintro ⟨x, w⟩
    change x * mkop k 0 0 + (w : R_30ᵐᵒᵖ) = _
    rw [mul_mkop_k]
  have hmem : ∀ z : R_30ᵐᵒᵖ × X, ψ₀ z ∈ I := by
    rintro ⟨x, w⟩
    exact I.add_mem (I.smul_mem x hg) (hXI w.property)
  set ψ : R_30ᵐᵒᵖ × X →ₗ[R_30ᵐᵒᵖ] I := LinearMap.codRestrict I ψ₀ hmem with hψ
  have hsurj : Function.Surjective ψ := by
    intro m
    obtain ⟨c, hc⟩ := hdvd (m : R_30ᵐᵒᵖ) m.property
    have hxval : mkop c 0 0 * mkop k 0 0 = mkop (k * c) 0 0 := by
      rw [mul_mkop_k, aopHom_mkop, entryop_mkop, mul_zero]
    have hwI : (m : R_30ᵐᵒᵖ) - mkop (k * c) 0 0 ∈ I := by
      refine I.sub_mem m.property ?_
      rw [← hxval]
      exact I.smul_mem _ hg
    have hwTf : (m : R_30ᵐᵒᵖ) - mkop (k * c) 0 0 ∈ rTf := by
      simp only [mem_rTf, map_sub, aopHom_mkop, hc, sub_self]
    refine ⟨(mkop c 0 0, ⟨_, ⟨hwI, hwTf⟩⟩), ?_⟩
    apply Subtype.ext
    change ψ₀ (mkop c 0 0, ⟨_, ⟨hwI, hwTf⟩⟩) = (m : R_30ᵐᵒᵖ)
    rw [hval]
    simp only [aopHom_mkop, entryop_mkop, mul_zero]
    abel
  -- the relation module `rAnn k`, embedded by `u ↦ (u, -u·[[k, 0], [0, 0]])`
  have hmemX : ∀ u : rAnn k, -((u : R_30ᵐᵒᵖ) * mkop k 0 0) ∈ X := by
    intro u
    have hu : aopHom (u : R_30ᵐᵒᵖ) * k = 0 := mem_rAnn.mp u.property
    refine ⟨neg_mem (I.smul_mem _ hg), ?_⟩
    change aopHom (-((u : R_30ᵐᵒᵖ) * mkop k 0 0)) = 0
    rw [map_neg, map_mul, aopHom_mkop, hu, neg_zero]
  set iN : (rAnn k) →ₗ[R_30ᵐᵒᵖ] X :=
    LinearMap.codRestrict X (-(mulRightOp (mkop k 0 0)).comp (rAnn k).subtype) hmemX with hiN
  set i : (rAnn k) →ₗ[R_30ᵐᵒᵖ] R_30ᵐᵒᵖ × X := LinearMap.prod (rAnn k).subtype iN with hi
  have hi1 : ∀ u : rAnn k, (i u).1 = (u : R_30ᵐᵒᵖ) := fun _ ↦ rfl
  have hi2 : ∀ u : rAnn k, ((i u).2 : R_30ᵐᵒᵖ) = -((u : R_30ᵐᵒᵖ) * mkop k 0 0) := fun _ ↦ rfl
  have hinj : Function.Injective i := by
    intro u v h
    exact Subtype.ext (congrArg Prod.fst h)
  have hex : Function.Exact i ψ := by
    rintro ⟨x, w⟩
    constructor
    · intro hz
      have hz' : x * mkop k 0 0 + (w : R_30ᵐᵒᵖ) = 0 := congrArg Subtype.val hz
      have hwa : aopHom (w : R_30ᵐᵒᵖ) = 0 := mem_rTf.mp (hXTf w.property)
      have hxa : aopHom x * k = 0 := by
        have h := congrArg aopHom hz'
        rw [map_add, map_mul, aopHom_mkop, hwa, add_zero, map_zero] at h
        exact h
      refine ⟨⟨x, mem_rAnn.mpr hxa⟩, ?_⟩
      refine Prod.ext rfl (Subtype.ext ?_)
      rw [hi2]
      exact (eq_neg_of_add_eq_zero_right hz').symm
    · rintro ⟨u, hu⟩
      rw [← hu]
      apply Subtype.ext
      change (i u).1 * mkop k 0 0 + ((i u).2 : R_30ᵐᵒᵖ) = (0 : R_30ᵐᵒᵖ)
      rw [hi1, hi2, add_neg_cancel]
  have := rAnn_projective k
  have : Module.Projective R_30ᵐᵒᵖ (R_30ᵐᵒᵖ × X) := projective_prod
  exact hasProjectiveDimensionLE_one_of_exact i ψ hex hinj hsurj

end R_30

/-! ## DART's `DIM_000004` cells for `RING_000030` -/

/-- **`2 ≤ gl.dim R_30`** (left): `R_30` is not left hereditary, `J` being a non-projective left
ideal. -/
theorem R_30_two_le_globalDimension : (2 : WithBot ℕ∞) ≤ globalDimension.{0} R_30 :=
  two_le_globalDimension_of_not_projective_ideal R_30 R_30.lJ_not_projective

/-- **`2 ≤ gl.dim R_30ᵐᵒᵖ`** (right): `R_30` is not right hereditary, `2·e·R_30` being a
non-projective right ideal. -/
theorem R_30_two_le_globalDimension_mop : (2 : WithBot ℕ∞) ≤ globalDimension.{0} R_30ᵐᵒᵖ :=
  two_le_globalDimension_of_not_projective_ideal R_30ᵐᵒᵖ R_30.rK_not_projective

end DartLean
