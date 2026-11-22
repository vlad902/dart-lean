module

public import DartLean.RingProperties.P_76.Def
public import DartLean.RingProperties.P_84.Def
public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.RingProperties.P_11.Def
public import DartLean.Slop.RingProperties.P_99.Def
public import DartLean.Slop.RingProperties.P_106.Def
public import DartLean.Slop.RingProperties.P_75.Def
public import DartLean.Slop.Injectivity.SimpleInjective
public import DartLean.Slop.Socle.LoewySeries
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

@[expose] public section

universe u

namespace DartLean

namespace SimpleInjectiveRules

/-! # Sufficient conditions for simple-injectivity (`P_107`)

Left-handed cores of the rules in `DartLean/Slop/RingTheorems/T_100416.lean`, `T_100420.lean`, `T_100421.lean`,
`T_100423.lean`, `T_100424.lean` and `T_100427.lean`.

* `P_107_left_of_P_75_left` — a left V ring is left simple-injective (Villamayor, Lam *Lectures*
  (3.75)): the simple image is an injective module.
* `P_107_left_of_isSimpleRing` — a simple ring is simple-injective: its socle is `0` or `R`.
* `P_107_left_of_central_socle` — if `socle R = R e` for a *central* idempotent `e`, then `R` is
  left simple-injective (maps into the semisimple socle are pushed through `r ↦ r e`).
* `P_107_left_and_right_of_semiprime` — semiprime with finitely generated left socle ⟹
  simple-injective on both sides (the socle is `R e`, `e` central; left/right socles agree).
* `P_107_left_of_chain_of_duo` — left uniserial ∧ right duo ⟹ left simple-injective.
* `P_107_left_of_comm_of_P_106` — commutative Ikeda–Nakayama ⟹ simple-injective.
-/

variable {R : Type u} [Ring R]

/-- Range of a map into `R` with simple range is an atom of the left-ideal lattice. -/
theorem isAtom_range {T : Ideal R} {f : T →ₗ[R] R} (hs : IsSimpleModule R (LinearMap.range f)) :
    IsAtom (LinearMap.range f) :=
  isSimpleModule_iff_isAtom.mp hs

/-- If a left ideal `K` is an atom and `0 ≠ k ∈ K` then `K = R k`. -/
theorem eq_span_of_isAtom {K : Ideal R} (hK : IsAtom K) {k : R} (hk : k ∈ K) (hk0 : k ≠ 0) :
    K = Ideal.span {k} := by
  have hle : Ideal.span {k} ≤ K := (Ideal.span_singleton_le_iff_mem K).mpr hk
  rcases hK.le_iff.mp hle with h | h
  · exact absurd (h ▸ Ideal.mem_span_singleton_self k : k ∈ (⊥ : Ideal R)) (by simpa using hk0)
  · exact h.symm

/-! ### T_100416: V rings -/

/-- **Villamayor (Lam, *Lectures*, (3.75)), easy direction, in `P_107` form**: a left V ring is
left simple-injective.  The simple image `f(T)` is an injective module (`P75.baer_of_simple`), so
`f` corestricted to it extends to `R`. -/
theorem P_107_left_of_P_75_left (h : P_75.left R) : P_107.left R := by
  intro T f hs
  have hb : Module.Baer R (LinearMap.range f) := P75.baer_of_simple h
  obtain ⟨g, hg⟩ := hb T f.rangeRestrict
  exact ⟨(LinearMap.range f).subtype ∘ₗ g, fun x hx => by simp [hg x hx]⟩

/-! ### T_100420: simple rings -/

/-- A semisimple ring is left simple-injective. -/
theorem P_107_left_of_isSemisimpleRing [IsSemisimpleRing R] : P_107.left R :=
  P_107_left_of_P_80_left (Module.injective_of_isSemisimpleRing R R)

/-- **A simple ring is left simple-injective.**  The socle is a two-sided ideal, so it is `0`
(vacuous case, `LOG_000575`) or `R` (semisimple, hence self-injective). -/
theorem P_107_left_of_isSimpleRing [IsSimpleRing R] : P_107.left R := by
  rcases eq_bot_or_eq_top (Ring.socle R).toTwoSided with h | h
  · refine P_107_left_of_socle_eq_bot (le_bot_iff.mp fun x hx => ?_)
    have : x ∈ (Ring.socle R).toTwoSided := Ideal.mem_toTwoSided.mpr hx
    rw [h] at this
    simpa using this
  · have h1 : (1 : R) ∈ Ring.socle R := Ideal.mem_toTwoSided.mp (h ▸ TwoSidedIdeal.mem_top _)
    have : IsSemisimpleRing R :=
      (socle_eq_top_iff_isSemisimpleRing R).mp ((Ideal.eq_top_iff_one _).mpr h1)
    exact P_107_left_of_isSemisimpleRing


/-! ### T_100424: left uniserial and right duo -/

/-- A right duo ring (`P_84.right`): `r t ∈ t R` for all `r, t`. -/
theorem exists_mul_eq_of_P_84_right (h : P_84.right R) (r t : R) : ∃ c : R, r * t = t * c := by
  have hI := h (Ideal.span {MulOpposite.op t})
  have hmem : MulOpposite.op t * MulOpposite.op r ∈ Ideal.span {MulOpposite.op t} :=
    Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.mp hmem
  refine ⟨x.unop, ?_⟩
  have := congrArg MulOpposite.unop hx
  simpa using this.symm

/-- **Left uniserial ∧ right duo ⟹ left simple-injective.**

Let `f : T → R` have simple image `K` and pick `t ∈ T` with `k = f t ≠ 0`.  Comparing `R t` with
the atom `K` gives `k ∈ R t ⊆ t R` (right duo), say `k = t c`.  For `x ∈ T`, `K = R k` gives
`f x = s k`, and `u = x - s t ∈ ker f`.  Comparing `R u` with `R t`: `t ∈ R u` would force
`k = 0`, so `u = a t` and `u c = a k = f u = 0`.  Hence `f x = s t c = x c`. -/
theorem P_107_left_of_chain_of_duo (hchain : P_76.left R) (hduo : P_84.right R) :
    P_107.left R := by
  rw [P_107_left_iff]
  intro T f hs
  have hK := isAtom_range hs
  obtain ⟨_, ⟨⟨t, htT⟩, rfl⟩, hk0⟩ := (Submodule.ne_bot_iff _).mp hK.1
  have hk0 : f ⟨t, htT⟩ ≠ 0 := by simpa using hk0
  set k := f ⟨t, htT⟩ with hkdef
  have hfmul : ∀ (a x : R) (hx : x ∈ T), f ⟨a * x, T.mul_mem_left a hx⟩ = a * f ⟨x, hx⟩ :=
    fun a x hx => by
      have := f.map_smul a ⟨x, hx⟩
      simpa using this
  have hKk : LinearMap.range f = Ideal.span {k} := eq_span_of_isAtom hK ⟨_, rfl⟩ hk0
  -- `k ∈ R t`
  have hkt : k ∈ Ideal.span {t} := by
    rcases hchain (LinearMap.range f) (Ideal.span {t}) with h | h
    · exact h ⟨_, rfl⟩
    · have ht0 : t ≠ 0 := by
        rintro rfl
        exact hk0 (by rw [hkdef]; convert f.map_zero)
      rw [← eq_span_of_isAtom hK (h (Ideal.mem_span_singleton_self t)) ht0]
      exact ⟨_, rfl⟩
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hkt
  obtain ⟨c, hc⟩ := exists_mul_eq_of_P_84_right hduo a t
  refine ⟨c, fun x hx => ?_⟩
  have hfx : f ⟨x, hx⟩ ∈ Ideal.span {k} := hKk ▸ ⟨_, rfl⟩
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hfx
  have huT : x - s * t ∈ T := T.sub_mem hx (T.mul_mem_left s htT)
  have hfu : f ⟨x - s * t, huT⟩ = 0 := by
    have : (⟨x - s * t, huT⟩ : T) = ⟨x, hx⟩ - ⟨s * t, T.mul_mem_left s htT⟩ := rfl
    rw [this, map_sub, hfmul s t htT, ← hs, sub_self]
  have hut : x - s * t ∈ Ideal.span {t} := by
    rcases hchain (Ideal.span {x - s * t}) (Ideal.span {t}) with h | h
    · exact h (Ideal.mem_span_singleton_self _)
    · obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self t))
      exfalso
      apply hk0
      have := hfmul b _ huT
      rw [hfu, mul_zero] at this
      rw [← this, hkdef]
      congr 1
      exact Subtype.ext hb.symm
  obtain ⟨a', ha'⟩ := Ideal.mem_span_singleton'.mp hut
  have hkey : (x - s * t) * c = 0 := by
    rw [← ha', mul_assoc, ← hc, ha, ← hfmul a' t htT]
    rw [← hfu]
    congr 1
    exact Subtype.ext ha'
  have : x * c = s * (t * c) := by
    rw [sub_mul, sub_eq_zero] at hkey
    rw [hkey, mul_assoc]
  rw [this, ← hc, ha, hs]

/-! ### T_100427: commutative Ikeda–Nakayama rings -/

/-- **A commutative Ikeda–Nakayama ring is simple-injective.**

Let `f : T → R` have simple image `K` and `s = f t₀ ≠ 0`.  If `K ∩ R t₀ = 0`, Ikeda–Nakayama
splits `1 = b + c` with `K b = 0` and `t₀ c = 0`, whence `s = s c = f (c t₀) = 0`; so
`K ⊆ R t₀` and `s = d t₀`.  Next `d` kills `ker f ∩ R t₀` (if `f (r t₀) = r s = 0` then
`r t₀ d = r s = 0`), so `d = b + c` with `b` killing `ker f` and `t₀ c = 0`.  Then `t₀ b = s`, and
for `x ∈ T` with `f x = r s` we get `x b = (x - r t₀) b + r t₀ b = r s = f x`. -/
theorem P_107_left_of_comm_of_P_106 (hc : P_1 R) (hIN : P_106.left R) : P_107.left R := by
  have mc : ∀ a b : R, a * b = b * a := fun a b => hc.is_comm.comm a b
  rw [P_107_left_iff]
  intro T f hs
  have hK := isAtom_range hs
  obtain ⟨_, ⟨⟨t, htT⟩, rfl⟩, hk0⟩ := (Submodule.ne_bot_iff _).mp hK.1
  have hs0 : f ⟨t, htT⟩ ≠ 0 := by simpa using hk0
  set s := f ⟨t, htT⟩ with hsdef
  have hfmul : ∀ (a x : R) (hx : x ∈ T), f ⟨a * x, T.mul_mem_left a hx⟩ = a * f ⟨x, hx⟩ :=
    fun a x hx => by
      have := f.map_smul a ⟨x, hx⟩
      simpa using this
  have hKs : LinearMap.range f = Ideal.span {s} := eq_span_of_isAtom hK ⟨_, rfl⟩ hs0
  -- Step 1: `s ∈ R t`.
  have hst : s ∈ Ideal.span {t} := by
    by_contra hns
    have hdisj : LinearMap.range f ⊓ Ideal.span {t} = ⊥ := by
      rcases hK.le_iff.mp (inf_le_left : LinearMap.range f ⊓ Ideal.span {t} ≤ _) with h | h
      · exact h
      · exact absurd ((inf_eq_left.mp h) ⟨_, rfl⟩) hns
    obtain ⟨b, c, hb, hcc, h1⟩ := (hIN (LinearMap.range f) (Ideal.span {t}) 1).mp
      (fun x hx => by rw [hdisj] at hx; simp [(Submodule.mem_bot R).mp hx])
    have hsb : s * b = 0 := hb s ⟨_, rfl⟩
    have htc : t * c = 0 := hcc t (Ideal.mem_span_singleton_self t)
    have hsc : s * c = 0 := by
      rw [hsdef, mc, ← hfmul c t htT]
      have : (⟨c * t, T.mul_mem_left c htT⟩ : T) = 0 := Subtype.ext (by simp [mc c t, htc])
      rw [this, map_zero]
    apply hs0
    rw [← mul_one s, h1, mul_add, hsb, hsc, add_zero]
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hst
  -- Step 2: split `d`.
  set T' : Ideal R := (LinearMap.ker f).map T.subtype with hT'
  have hmemT' : ∀ (x : R) (hx : x ∈ T), f ⟨x, hx⟩ = 0 → x ∈ T' := fun x hx h0 =>
    ⟨⟨x, hx⟩, LinearMap.mem_ker.mpr h0, rfl⟩
  obtain ⟨b, c, hb, hcc, hdbc⟩ := (hIN T' (Ideal.span {t}) d).mp (by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.mp hx
    obtain ⟨⟨y, hyT⟩, hy0, rfl⟩ := hx1
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hx2
    have hr : r * t = y := hr
    have hy0 : f ⟨y, hyT⟩ = 0 := hy0
    have hrs : r * s = 0 := by
      rw [← hfmul r t htT, ← hy0]
      congr 1
      exact Subtype.ext hr
    change y * d = 0
    rw [← hr, mul_assoc, mc t d, hd, hrs])
  have htb : t * b = s := by
    have htc : t * c = 0 := hcc t (Ideal.mem_span_singleton_self t)
    rw [← hd, mc d t, hdbc, mul_add, htc, add_zero]
  refine ⟨b, fun x hx => ?_⟩
  have hfx : f ⟨x, hx⟩ ∈ Ideal.span {s} := hKs ▸ ⟨_, rfl⟩
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hfx
  have huT : x - r * t ∈ T := T.sub_mem hx (T.mul_mem_left r htT)
  have hfu : f ⟨x - r * t, huT⟩ = 0 := by
    have : (⟨x - r * t, huT⟩ : T) = ⟨x, hx⟩ - ⟨r * t, T.mul_mem_left r htT⟩ := rfl
    rw [this, map_sub, hfmul r t htT, ← hr, sub_self]
  have hub : (x - r * t) * b = 0 := hb _ (hmemT' _ huT hfu)
  rw [sub_mul, sub_eq_zero, mul_assoc, htb] at hub
  rw [hub, hr]

/-! ### T_100421: semiprime rings with finitely generated socle -/

open MulOpposite in
/-- **Central socle criterion.**  If the left socle is `R e` for a central idempotent `e`, then
`R` is left simple-injective.

Given `f : T → R` with simple image, `f(T) ⊆ socle R = R e`, so `f x = e f x = f (x e)`.  The
left ideal `L = T ∩ socle R` is a submodule of the semisimple module `socle R`, so the
restriction of `f` to `L` extends to `socle R`; precomposing with `r ↦ r e : R → socle R` gives
the extension.  (Simplicity of the image is only used to place it inside the socle.) -/
theorem P_107_left_of_central_socle {e : R} (he : IsIdempotentElem e) (hcen : ∀ r : R, e * r = r * e)
    (hS : Ring.socle R = Ideal.span {e}) : P_107.left R := by
  intro T f hs
  let S : Ideal R := Ring.socle R
  let L : Submodule R S := Submodule.comap S.subtype T
  let ι : L →ₗ[R] T := LinearMap.codRestrict T (S.subtype ∘ₗ L.subtype) (fun x => x.property)
  obtain ⟨h, hh⟩ := IsSemisimpleModule.extension_property (R := R) (M := S) L.subtype
    L.injective_subtype (f ∘ₗ ι)
  have hmulS : ∀ r : R, r * e ∈ S := fun r => by
    change r * e ∈ Ring.socle R
    rw [hS]; exact Ideal.mul_mem_left _ r (Ideal.mem_span_singleton_self e)
  let μ : R →ₗ[R] S := LinearMap.codRestrict S (LinearMap.mulRight R e) hmulS
  refine ⟨h ∘ₗ μ, fun x hx => ?_⟩
  have hxe : x * e ∈ T := by rw [← hcen]; exact T.mul_mem_left e hx
  have hmemL : μ x ∈ L := hxe
  have h1 : h (μ x) = f ⟨x * e, hxe⟩ := by
    have := congrArg (fun φ => φ ⟨μ x, hmemL⟩) hh
    refine this.trans (congrArg f (Subtype.ext ?_))
    rfl
  have hrange : f ⟨x, hx⟩ ∈ Ring.socle R := by
    have hle : LinearMap.range f ≤ Ring.socle R := TauCeti.le_socle hs
    exact hle ⟨_, rfl⟩
  rw [hS] at hrange
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp hrange
  have h2 : f ⟨x * e, hxe⟩ = e * f ⟨x, hx⟩ := by
    have := f.map_smul e ⟨x, hx⟩
    simp only [smul_eq_mul] at this
    rw [← this]
    congr 1
    exact Subtype.ext (by simp [hcen x])
  rw [LinearMap.comp_apply, h1, h2, ← hy, ← mul_assoc, hcen y, mul_assoc,
    he.eq]

/-- **Semiprime version of `isAtom_span_singleton_of_corner`.**  If `e ≠ 0` is idempotent in a
semiprime ring and every nonzero `e a e` has a left inverse in `e R e`, then `R e` is a minimal
left ideal.  (Semiprimeness gives, for `0 ≠ y ∈ R e`, some `s` with `e s y ≠ 0`.) -/
theorem isAtom_span_of_corner_semiprime (h11 : P_11 R) {e : R} (he : IsIdempotentElem e)
    (he0 : e ≠ 0) (hinv : ∀ a : R, e * a * e ≠ 0 → ∃ b : R, (e * b * e) * (e * a * e) = e) :
    IsAtom (Ideal.span ({e} : Set R)) := by
  refine ⟨span_singleton_ne_bot he0, fun J hJ => ?_⟩
  by_contra hJ0
  obtain ⟨y, hyJ, hy0⟩ := (Submodule.ne_bot_iff J).mp hJ0
  obtain ⟨t, ht⟩ := mem_span_singleton_iff.mp (hJ.le hyJ)
  have hye : y * e = y := by rw [← ht, mul_assoc, he.eq]
  have hex : ∃ s : R, e * s * y ≠ 0 := by
    by_contra hc
    push Not at hc
    refine hy0 (h11 y fun r => ?_)
    calc y * r * y = (y * e) * r * y := by rw [hye]
      _ = y * (e * r * y) := by simp only [mul_assoc]
      _ = 0 := by rw [hc r, mul_zero]
  obtain ⟨s, hs⟩ := hex
  have hform : e * (s * y) * e = e * s * y := by
    have h1 : e * (s * y) * e = e * s * (y * e) := by simp [mul_assoc]
    rw [h1, hye]
  obtain ⟨b, hb⟩ := hinv (s * y) (by rw [hform]; exact hs)
  rw [hform] at hb
  have heJ : e ∈ J := by
    have hmem : ((e * b * e) * (e * s)) * y ∈ J := J.smul_mem ((e * b * e) * (e * s)) hyJ
    rwa [mul_assoc (e * b * e) (e * s) y, hb] at hmem
  exact hJ.ne (le_antisymm hJ.le (span_singleton_le_iff.mpr heJ))

open MulOpposite in
theorem op_mul_mul_op (e a : R) : op e * op a * op e = op (e * a * e) := by
  simp [← op_mul, mul_assoc]

open MulOpposite in
/-- **Semiprime: a minimal left ideal `R e` gives a minimal right ideal `e R`.** -/
theorem isAtom_op_of_isAtom (h11 : P_11 R) {e : R} (he : IsIdempotentElem e)
    (hI : IsAtom (Ideal.span ({e} : Set R))) :
    IsAtom (Ideal.span ({op e} : Set Rᵐᵒᵖ)) := by
  have he0 : e ≠ 0 := fun h => hI.1 (by rw [h]; simp)
  refine isAtom_span_of_corner_semiprime (R := Rᵐᵒᵖ) (P_11.symmetric h11)
    (congrArg op he.eq |>.symm.trans (op_mul e e) |>.symm) (by simpa using he0) ?_
  intro a ha
  have ha' : op e * a * op e = op (e * a.unop * e) := by
    simpa using op_mul_mul_op e a.unop
  have hane : e * a.unop * e ≠ 0 := fun h => ha (by rw [ha', h, op_zero])
  obtain ⟨b, _, hb2⟩ := exists_corner_inverse he hI hane
  exact ⟨op b, by rw [op_mul_mul_op, ha', ← op_mul, hb2]⟩

open MulOpposite in
/-- **Semiprime: a minimal right ideal `g R` gives a minimal left ideal `R g`.** -/
theorem isAtom_of_isAtom_op (h11 : P_11 R) {g : R} (hg : IsIdempotentElem g)
    (hI : IsAtom (Ideal.span ({op g} : Set Rᵐᵒᵖ))) :
    IsAtom (Ideal.span ({g} : Set R)) := by
  have hg0 : g ≠ 0 := fun h => hI.1 (by rw [h]; simp)
  have hgo : IsIdempotentElem (op g) :=
    (congrArg op hg.eq |>.symm.trans (op_mul g g) |>.symm)
  refine isAtom_span_of_corner_semiprime h11 hg hg0 fun a ha => ?_
  have hane : op g * op a * op g ≠ 0 := by
    intro h
    apply ha
    rw [op_mul_mul_op] at h
    exact op_injective (h.trans op_zero.symm)
  obtain ⟨b, _, hb2⟩ := exists_corner_inverse hgo hI hane
  refine ⟨b.unop, ?_⟩
  have := congrArg unop hb2
  rw [op_mul_mul_op, show op g * b * op g = op (g * b.unop * g) by
    simpa using op_mul_mul_op g b.unop, ← op_mul, unop_op, unop_op] at this
  exact this

open MulOpposite in
/-- In a semiprime ring the left socle is contained in the right socle. -/
theorem op_mem_socle_op (h11 : P_11 R) {x : R} (hx : x ∈ Ring.socle R) : op x ∈ Ring.socle Rᵐᵒᵖ := by
  let J : Ideal R :=
    { carrier := {x | op x ∈ Ring.socle Rᵐᵒᵖ}
      add_mem' := fun ha hb => by simpa using (Ring.socle Rᵐᵒᵖ).add_mem ha hb
      zero_mem' := by simp
      smul_mem' := fun r x hx => by
        change op (r * x) ∈ Ring.socle Rᵐᵒᵖ
        rw [op_mul]
        exact Ideal.mul_mem_right _ _ hx }
  have hle : Ring.socle R ≤ J := by
    rw [socle_eq_sSup_atoms]
    refine sSup_le fun I hI => ?_
    obtain ⟨e, he, -, rfl⟩ := exists_isIdempotentElem_of_isAtom h11 hI
    refine span_singleton_le_iff.mpr ?_
    change op e ∈ Ring.socle Rᵐᵒᵖ
    rw [socle_eq_sSup_atoms]
    exact (le_sSup (s := {p : Ideal Rᵐᵒᵖ | IsAtom p}) (isAtom_op_of_isAtom h11 he hI))
      (Ideal.mem_span_singleton_self _)
  exact hle hx

open MulOpposite in
/-- In a semiprime ring the right socle is contained in the left socle. -/
theorem mem_socle_of_op_mem (h11 : P_11 R) {x : R} (hx : op x ∈ Ring.socle Rᵐᵒᵖ) : x ∈ Ring.socle R := by
  let J : Ideal Rᵐᵒᵖ :=
    { carrier := {z | unop z ∈ Ring.socle R}
      add_mem' := fun ha hb => by simpa using (Ring.socle R).add_mem ha hb
      zero_mem' := by simp
      smul_mem' := fun r z hz => by
        change unop (r * z) ∈ Ring.socle R
        rw [unop_mul]
        exact Ideal.mul_mem_right _ _ hz }
  have hle : Ring.socle Rᵐᵒᵖ ≤ J := by
    rw [socle_eq_sSup_atoms]
    refine sSup_le fun I hI => ?_
    obtain ⟨g, hg, -, rfl⟩ := exists_isIdempotentElem_of_isAtom (P_11.symmetric h11) hI
    refine span_singleton_le_iff.mpr ?_
    change unop g ∈ Ring.socle R
    have hgu : IsIdempotentElem (unop g) := by
      change unop g * unop g = unop g
      rw [← unop_mul, hg.eq]
    rw [socle_eq_sSup_atoms]
    exact (le_sSup (s := {p : Ideal R | IsAtom p}) (isAtom_of_isAtom_op h11 hgu (by simpa using hI)))
      (Ideal.mem_span_singleton_self _)
  exact hle hx

/-- **Semiprime ring with finitely generated left socle: the socle is `R e`, `e` a central
idempotent.**  Brauer gives `socle R = R e`.  As the socle is two-sided, `e r = e r e`; then
`x = (1 - e) r e` satisfies `x s x = (1 - e) r (e s (1 - e)) r e = 0`, so `x = 0` and
`r e = e r e = e r`. -/
theorem exists_central_socle (h11 : P_11 R) (hfg : (Ring.socle R).FG) :
    ∃ e : R, IsIdempotentElem e ∧ (∀ r : R, e * r = r * e) ∧ Ring.socle R = Ideal.span {e} := by
  obtain ⟨e, he, hS⟩ := exists_isIdempotentElem_socle h11 hfg
  have hes : e ∈ Ring.socle R := hS ▸ Ideal.mem_span_singleton_self e
  have h1 : ∀ r : R, e * r * e = e * r := fun r => by
    have : e * r ∈ Ring.socle R := Ideal.mul_mem_right _ _ hes
    rw [hS] at this
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp this
    rw [← hy, mul_assoc, he.eq]
  have hz : ∀ s : R, e * s * (1 - e) = 0 := fun s => by
    rw [mul_sub, mul_one, h1, sub_self]
  have h2 : ∀ r : R, (1 - e) * r * e = 0 := fun r => h11 _ fun s => by
    calc (1 - e) * r * e * s * ((1 - e) * r * e) = (1 - e) * r * (e * s * (1 - e)) * r * e := by
          simp only [mul_assoc]
      _ = 0 := by rw [hz, mul_zero, zero_mul, zero_mul]
  refine ⟨e, he, fun r => ?_, hS⟩
  have := h2 r
  rw [sub_mul, sub_mul, one_mul, sub_eq_zero, h1] at this
  exact this.symm

open MulOpposite in
/-- **Semiprime ∧ finitely generated left socle ⟹ simple-injective on both sides.** -/
theorem P_107_left_and_right_of_semiprime (h11 : P_11 R) (hfg : P_99.left R) :
    P_107.left R ∧ P_107.right R := by
  obtain ⟨e, he, hcen, hS⟩ := exists_central_socle h11 hfg
  refine ⟨P_107_left_of_central_socle he hcen hS, ?_⟩
  have heo : IsIdempotentElem (op e) :=
    (congrArg op he.eq |>.symm.trans (op_mul e e) |>.symm)
  have hceno : ∀ r : Rᵐᵒᵖ, op e * r = r * op e := fun r => by
    apply unop_injective
    simp [hcen r.unop]
  refine P_107_left_of_central_socle (R := Rᵐᵒᵖ) heo hceno (le_antisymm (fun z hz => ?_) ?_)
  · have hz' : z.unop ∈ Ring.socle R := mem_socle_of_op_mem h11 (by simpa using hz)
    rw [hS] at hz'
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp hz'
    refine Ideal.mem_span_singleton'.mpr ⟨op y, ?_⟩
    apply unop_injective
    simp [← hy, hcen y]
  · refine span_singleton_le_iff.mpr (op_mem_socle_op h11 ?_)
    exact hS ▸ Ideal.mem_span_singleton_self e

end SimpleInjectiveRules

end DartLean
