module

public import DartLean.Slop.Matrix.CornerMetaProperty
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.Annihilators.CentralCover
public import DartLean.Slop.Annihilators.FiniteLocalRing
public import DartLean.Slop.RingTheorems.T_180
public import DartLean.Slop.NewMetaProperties.MP_100001
public import DartLean.RingProperties.P_40.Def
public import DartLean.RingProperties.P_37.Def
public import DartLean.Slop.RingProperties.P_32.Meta
public import DartLean.Slop.RingProperties.P_88.Meta
public import DartLean.Slop.RingProperties.P_176.Meta
public import DartLean.Slop.RingProperties.P_110.Meta
public import DartLean.Slop.RingTheorems.T_77
public import DartLean.Slop.RingTheorems.T_91
public import DartLean.Slop.RingTheorems.T_95
public import DartLean.Slop.RingTheorems.T_100
public import DartLean.Slop.RingTheorems.T_105
public import DartLean.Slop.RingTheorems.T_133
public import DartLean.Slop.RingTheorems.T_137
public import DartLean.Slop.RingTheorems.T_159
public import DartLean.Slop.RingTheorems.T_160
public import DartLean.Slop.RingTheorems.T_252
public import DartLean.Slop.RingTheorems.T_476
public import DartLean.Slop.RingTheorems.T_575
public import DartLean.Slop.RingTheorems.T_100363
public import DartLean.Slop.RingTheorems.T_100586
public import DartLean.Slop.RingTheorems.T_100596
public import DartLean.Slop.RingTheorems.T_100706
public import DartLean.Slop.RingTheorems.T_100973
public import DartLean.Slop.RingTheorems.T_100991
public import DartLean.Slop.RingTheorems.T_101028
public import DartLean.Slop.RingTheorems.T_101080

@[expose] public section

/-! # Minimal right ideals of an abelian left CS ring sit in a local factor

* `exists_primitive_central`: in an abelian left CS ring, for `s ≠ 0` with `s e ∈ {0, s}` for
  every idempotent `e` (e.g. `s` generating a minimal right ideal), there is an idempotent `h`
  with `s h = s` that is primitive (`e h ∈ {0, h}` for every idempotent `e`).  Proof: let `W` be
  the left ideal of the `y` with `y g = y` for some idempotent `g` with `s g = 0`; `W ∩ R s = 0`.
  By CS, `W` is essential in a summand `R f`; then `s f = 0`, and `h = 1 - f` is primitive since
  `e h` or `h - e h` lies in `W ⊆ R f`.
* `extends_of_corner`: for a central idempotent `k` of `S` whose corner `kSk` is left
  simple-injective, a map `f : T → S` with simple image fixed by `k` extends to `S`.
* `P_107_right_of_corners`: an abelian left CS ring whose corners at nonzero primitive central
  idempotents are right simple-injective is right simple-injective.
* `P_107_right_of_local`: a local ring that is left continuous, left FI-injective, left
  Ikeda–Nakayama, semicommutative and left ACCP is right simple-injective (either its right socle
  is zero, or it is quasi-Frobenius by a chain of existing rules).
* `P_107_right`: the global statement, combining the three.
-/

universe u

namespace DartLean

namespace AbelianCSMinimalFactor

open IdealHomExtension MulOpposite

section Primitive

variable {R : Type u} [Ring R]

/-- In an abelian left CS ring, an element `s` with `s e ∈ {0, s}` for every idempotent `e`
is fixed by a primitive idempotent `h`. -/
theorem exists_primitive_central (h40 : P_40 R) (hcs : IsCSRing R) {s : R}
    (hse : ∀ e : R, IsIdempotentElem e → s * e = 0 ∨ s * e = s) :
    ∃ h : R, IsIdempotentElem h ∧ s * h = s ∧
      ∀ e : R, IsIdempotentElem e → e * h = 0 ∨ e * h = h := by
  have hc : ∀ e : R, IsIdempotentElem e → ∀ x : R, e * x = x * e := h40
  -- the product of two (central) idempotents is idempotent
  have idem_mul : ∀ a b : R, IsIdempotentElem a → IsIdempotentElem b → IsIdempotentElem (a * b) :=
    fun a b ha hb => by
      change a * b * (a * b) = a * b
      rw [mul_assoc, ← mul_assoc b a b, ← hc a ha b, mul_assoc, hb.eq, ← mul_assoc, ha.eq]
  let W : Ideal R :=
    { carrier := {y | ∃ g : R, IsIdempotentElem g ∧ s * g = 0 ∧ y * g = y}
      add_mem' := by
        rintro y₁ y₂ ⟨g₁, hg₁, hsg₁, hy₁⟩ ⟨g₂, hg₂, hsg₂, hy₂⟩
        refine ⟨1 - (1 - g₁) * (1 - g₂), (idem_mul _ _ hg₁.one_sub hg₂.one_sub).one_sub, ?_, ?_⟩
        · rw [mul_sub, mul_one, ← mul_assoc, mul_sub s 1 g₁, mul_one, hsg₁, sub_zero,
            mul_sub, mul_one, hsg₂, sub_zero, sub_self]
        · have e1 : y₁ * (1 - g₁) = 0 := by rw [mul_sub, mul_one, hy₁, sub_self]
          have e2 : y₂ * (1 - g₂) = 0 := by rw [mul_sub, mul_one, hy₂, sub_self]
          have hcomm : (1 - g₁) * (1 - g₂) = (1 - g₂) * (1 - g₁) := hc _ hg₁.one_sub _
          have p1 : y₁ * ((1 - g₁) * (1 - g₂)) = 0 := by rw [← mul_assoc, e1, zero_mul]
          have p2 : y₂ * ((1 - g₁) * (1 - g₂)) = 0 := by rw [hcomm, ← mul_assoc, e2, zero_mul]
          rw [mul_sub, mul_one, add_mul, p1, p2, add_zero, sub_zero]
      zero_mem' := ⟨0, IsIdempotentElem.zero, mul_zero s, mul_zero 0⟩
      smul_mem' := by
        rintro r y ⟨g, hg, hsg, hy⟩
        exact ⟨g, hg, hsg, by rw [smul_eq_mul, mul_assoc, hy]⟩ }
  have memW : ∀ g : R, IsIdempotentElem g → s * g = 0 → g ∈ W := fun g hg hsg => ⟨g, hg, hsg, hg.eq⟩
  obtain ⟨D, ⟨D', hDD'⟩, hWD⟩ := hcs W
  obtain ⟨f, hf, hDf⟩ := DartLean.exists_isIdempotentElem_mem_iff_of_isCompl hDD'
  have hWf : ∀ y ∈ W, y * f = y := fun y hy => (hDf y).mp (hWD.1 hy)
  -- `s f = 0`: otherwise `R (s f) ≤ R f` meets `W`, but `W ∩ R s = 0`
  have hsf : s * f = 0 := by
    by_contra hne
    have hK : Ideal.span {s * f} ≤ D := by
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, hDf, mul_assoc, hf.eq]
    have hK0 : Ideal.span {s * f} ≠ ⊥ := by
      rwa [Ne, Ideal.span_singleton_eq_bot]
    obtain ⟨y, hy, hy0⟩ := Submodule.ne_bot_iff _ |>.mp (hWD.2 _ hK hK0)
    obtain ⟨⟨g, hg, hsg, hyg⟩, hyK⟩ := Submodule.mem_inf.mp hy
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hyK
    apply hy0
    rw [← hyg, mul_assoc, mul_assoc, hc f hf g, ← mul_assoc s, hsg, zero_mul, mul_zero]
  refine ⟨1 - f, hf.one_sub, by rw [mul_sub, mul_one, hsf, sub_zero], fun e he => ?_⟩
  have hk : IsIdempotentElem (e * (1 - f)) := idem_mul _ _ he hf.one_sub
  have hkf : e * (1 - f) * f = 0 := by
    rw [mul_assoc, sub_mul, one_mul, hf.eq, sub_self, mul_zero]
  rcases hse _ hk with h0 | h1
  · left
    rw [← hWf _ (memW _ hk h0), hkf]
  · right
    have hm : IsIdempotentElem ((1 - e) * (1 - f)) := idem_mul _ _ he.one_sub hf.one_sub
    have hsm : s * ((1 - e) * (1 - f)) = 0 := by
      rw [sub_mul, one_mul, mul_sub, h1, mul_sub, mul_one, hsf, sub_zero, sub_self]
    have hmf := hWf _ (memW _ hm hsm)
    have h0 : (1 - e) * (1 - f) = 0 := by
      rw [← hmf, mul_assoc, sub_mul 1 f f, one_mul, hf.eq, sub_self, mul_zero]
    rw [sub_mul, one_mul, sub_eq_zero] at h0
    exact h0.symm

end Primitive

section Corner

variable {S : Type u} [Ring S] {k : S} (hk : IsIdempotentElem k)

/-- For a central idempotent `k` of `S` whose corner `kSk` is left simple-injective, a map
`f : T → S` with simple image fixed by `k` extends to `S`. -/
theorem extends_of_corner (hc : ∀ x : S, k * x = x * k) (hC : P_107.left hk.Corner)
    {T : Ideal S} (f : T →ₗ[S] S) (hsimple : IsSimpleModule S (LinearMap.range f))
    (hV : ∀ t : T, k * f t = f t) : Extends f := by
  have memC : ∀ x : S, k * x = x → x ∈ Subsemigroup.corner k := fun x hx =>
    (Subsemigroup.mem_corner_iff hk).mpr ⟨hx, by rw [← hc, hx]⟩
  let TC : Ideal hk.Corner :=
    { carrier := {x | x.val ∈ T}
      add_mem' := fun {a b} ha hb => T.add_mem ha hb
      zero_mem' := T.zero_mem
      smul_mem' := fun c x hx => T.mul_mem_left c.val hx }
  let g : TC →ₗ[hk.Corner] hk.Corner :=
    { toFun := fun x => ⟨f ⟨x.val.val, x.property⟩, memC _ (hV _)⟩
      map_add' := fun x y => Subtype.ext (map_add f ⟨x.val.val, x.property⟩ ⟨y.val.val, y.property⟩)
      map_smul' := fun c x => Subtype.ext (f.map_smul c.val ⟨x.val.val, x.property⟩) }
  have hg : ∀ x : TC, (g x).val = f ⟨x.val.val, x.property⟩ := fun _ => rfl
  -- `k t ∈ T` lies in the corner and has the same image as `t`
  have kt : ∀ t : T, (⟨k * t.val, memC _ (by rw [← mul_assoc, hk.eq])⟩ : hk.Corner) ∈ TC :=
    fun t => T.mul_mem_left k t.property
  have fkt : ∀ t : T, f ⟨k * t.val, T.mul_mem_left k t.property⟩ = f t := fun t =>
    (f.map_smul k t).trans (hV t)
  have hsimpleC : IsSimpleModule hk.Corner (LinearMap.range g) := by
    rw [isSimpleModule_iff_toSpanSingleton_surjective]
    obtain ⟨_, hS⟩ := isSimpleModule_iff_toSpanSingleton_surjective.mp hsimple
    refine ⟨?_, ?_⟩
    · obtain ⟨⟨w, hw⟩, hw0⟩ := exists_ne (0 : LinearMap.range f)
      obtain ⟨t, rfl⟩ := hw
      refine ⟨⟨⟨g ⟨_, kt t⟩, ⟨_, rfl⟩⟩, 0, fun h => hw0 ?_⟩⟩
      have := congrArg (fun z : LinearMap.range g => z.val.val) h
      simp only [hg] at this
      exact Subtype.ext ((fkt t).symm.trans this)
    · rintro ⟨_, ⟨x, rfl⟩⟩ hx0 ⟨_, ⟨x', rfl⟩⟩
      have hx0' : (⟨f ⟨x.val.val, x.property⟩, ⟨_, rfl⟩⟩ : LinearMap.range f) ≠ 0 := fun h => hx0 (by
        apply Subtype.ext; apply Subtype.ext
        change f ⟨x.val.val, x.property⟩ = 0
        exact congrArg Subtype.val h)
      obtain ⟨r, hr⟩ := hS _ hx0' ⟨f ⟨x'.val.val, x'.property⟩, ⟨_, rfl⟩⟩
      have hr' : r * f ⟨x.val.val, x.property⟩ = f ⟨x'.val.val, x'.property⟩ := congrArg Subtype.val hr
      refine ⟨⟨k * r * k, r, rfl⟩, ?_⟩
      apply Subtype.ext; apply Subtype.ext
      change k * r * k * f ⟨x.val.val, x.property⟩ = f ⟨x'.val.val, x'.property⟩
      rw [mul_assoc, hV ⟨x.val.val, x.property⟩, mul_assoc, hr', hV]
  obtain ⟨G, hG⟩ := hC TC g hsimpleC
  set c : hk.Corner := G 1 with hcdef
  have hGx : ∀ x : hk.Corner, G x = x * c := fun x => by
    rw [hcdef, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  refine ⟨LinearMap.toSpanSingleton S S c.val, fun t ht => ?_⟩
  rw [LinearMap.toSpanSingleton_apply, smul_eq_mul, ← fkt ⟨t, ht⟩]
  have h1 := hG ⟨k * t, memC _ (by rw [← mul_assoc, hk.eq])⟩ (kt ⟨t, ht⟩)
  have h2 := congrArg Subtype.val ((hGx _).symm.trans h1)
  change k * t * c.val = f ⟨k * t, _⟩ at h2
  rw [← h2, hc, mul_assoc, DartLean.Corner.e_mul_coe]

end Corner

section Reduction

variable {R : Type u} [Ring R]

/-- **Reduction to primitive central corners.** An abelian left CS ring whose corners at nonzero
primitive (central) idempotents are all right simple-injective is right simple-injective. -/
theorem P_107_right_of_corners (h40 : P_40 R) (hcs : IsCSRing R)
    (hloc : ∀ {h : R} (hh : IsIdempotentElem h), h ≠ 0 →
      (∀ e : R, IsIdempotentElem e → e * h = 0 ∨ e * h = h) → P_107.right hh.Corner) :
    P_107.right R := by
  have hc : ∀ e : R, IsIdempotentElem e → ∀ x : R, e * x = x * e := h40
  change ∀ (T : Ideal Rᵐᵒᵖ) (f : T →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ),
    IsSimpleModule Rᵐᵒᵖ (LinearMap.range f) → Extends f
  intro T f hsimple
  obtain ⟨_, hS⟩ := isSimpleModule_iff_toSpanSingleton_surjective.mp hsimple
  obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : LinearMap.range f)
  have hv0' : v ≠ 0 := fun h => hv0 (Subtype.ext h)
  -- the central idempotents of `R` act on the left of `Rᵐᵒᵖ` centrally
  have hcop : ∀ e : R, IsIdempotentElem e → ∀ y : Rᵐᵒᵖ, op e * y = y * op e := fun e he y => by
    apply unop_injective
    simp [hc e he y.unop]
  have hse : ∀ e : R, IsIdempotentElem e → v.unop * e = 0 ∨ v.unop * e = v.unop := by
    intro e he
    by_cases h0 : op e * v = 0
    · left
      apply op_injective
      simpa using h0
    · right
      have hmem : op e * v ∈ LinearMap.range f := (LinearMap.range f).smul_mem (op e) hv
      obtain ⟨r, hr⟩ := hS ⟨op e * v, hmem⟩ (fun h => h0 (congrArg Subtype.val h)) ⟨v, hv⟩
      have hr' : r * (op e * v) = v := congrArg Subtype.val hr
      have key : op e * v = v := by
        calc op e * v = op e * (r * (op e * v)) := by rw [hr']
          _ = r * (op e * op e) * v := by
            rw [← mul_assoc, ← mul_assoc, hcop e he r]; simp only [mul_assoc]
          _ = v := by rw [← op_mul, he.eq, mul_assoc, hr']
      apply op_injective
      simpa using key
  obtain ⟨h, hh, hsh, hprim⟩ := exists_primitive_central h40 hcs hse
  have hh0 : h ≠ 0 := by
    rintro rfl
    exact hv0' (unop_injective (by simpa using hsh.symm))
  have hk := RingRelationMeta.idemOp hh
  have hvk : op h * v = v := by
    apply unop_injective
    simpa using hsh
  have hV : ∀ t : T, op h * f t = f t := fun t => by
    obtain ⟨r, hr⟩ := hS ⟨v, hv⟩ hv0 ⟨f t, ⟨t, rfl⟩⟩
    have hr' : r * v = f t := congrArg Subtype.val hr
    rw [← hr', ← mul_assoc, hcop h hh r, mul_assoc, hvk]
  have hC : P_107.left hk.Corner :=
    P_107.well_defined (RingRelationMeta.cornerOp hh) (hloc hh hh0 hprim)
  exact extends_of_corner hk (hcop h hh) hC f hsimple hV

/-- `R ≃+* eRe × (1 - e)R(1 - e)` for a central idempotent `e`. -/
def centralCornerEquiv {e : R} (he : IsIdempotentElem e) (hc : ∀ x : R, e * x = x * e) :
    R ≃+* he.Corner × he.one_sub.Corner :=
  { FiniteLocalRing.cornerEquiv he hc with
    map_mul' := fun x y => by
      have ce : ∀ {a : R}, (∀ z : R, a * z = z * a) → IsIdempotentElem a →
          ∀ x y : R, a * (x * y) * a = a * x * a * (a * y * a) := fun {a} ha hai x y => by
        have h3 : ∀ z, a * z * a = a * z := fun z => by
          rw [mul_assoc, ← ha z, ← mul_assoc, hai.eq]
        rw [h3, h3, h3, ← mul_assoc (a * x) a y, mul_assoc a x a, ← ha x, ← mul_assoc a a x,
          hai.eq, mul_assoc a x y]
      have hc' : ∀ z : R, (1 - e) * z = z * (1 - e) := FiniteLocalRing.one_sub_central hc
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · exact ce hc he x y
      · exact ce hc' he.one_sub x y
    map_add' := fun x y => by
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · change e * (x + y) * e = e * x * e + e * y * e
        rw [mul_add, add_mul]
      · change (1 - e) * (x + y) * (1 - e) = (1 - e) * x * (1 - e) + (1 - e) * y * (1 - e)
        rw [mul_add, add_mul] }

/-- A property passing to ring direct factors passes to the corner at a central idempotent. -/
theorem left_corner_of_MP_100001 {P : RingProperty.{u}} (hP : MP_100001 P) {e : R}
    (he : IsIdempotentElem e) (hc : ∀ x : R, e * x = x * e) (h : P.left R) : P.left he.Corner :=
  hP (P.well_defined (centralCornerEquiv he hc) h)

/-- At a nonzero primitive idempotent `e`, the corner `eRe` is nontrivial and has only the
trivial idempotents. -/
theorem P_37_corner {e : R} (he : IsIdempotentElem e)
    (hprim : ∀ x : R, IsIdempotentElem x → x * e = 0 ∨ x * e = e) : P_37 he.Corner := by
  intro x hx
  have hxv : IsIdempotentElem x.val := by
    change x.val * x.val = x.val
    rw [← DartLean.Corner.coe_mul, hx.eq]
  rcases hprim _ hxv with h0 | h1
  · left
    apply Subtype.ext
    rw [← DartLean.Corner.coe_mul_e he x, h0]; rfl
  · right
    apply Subtype.ext
    rw [← DartLean.Corner.coe_mul_e he x, h1]; rfl

end Reduction

section Local

variable {A : Type u} [Ring A]

/-- **The local case.** A local ring that is left continuous, left FI-injective, left
Ikeda–Nakayama, semicommutative and left ACCP is right simple-injective: if its right socle is
zero this is vacuous (`T_575`); otherwise it is right Kasch (`T_252`), right duo
(`T_160`, `T_100706`), right CS (`T_100586`), left Kasch (`T_100991`), left then right
T-nilpotent (`T_101028`, `T_100973`), right perfect (`T_105`), hence quasi-Frobenius
(`T_101080`), hence right self-injective (`T_77`). -/
theorem P_107_right_of_local (h23 : P_23 A) (h92 : P_92.left A) (h108 : P_108.left A)
    (h106 : P_106.left A) (h32 : P_32 A) (h88 : P_88.left A) : P_107.right A := by
  by_cases h100 : P_100.right A
  · have h81r : P_81.right A := T_252 ⟨h23, h100⟩
    have h84r : P_84.right A := T_100706_mirror ⟨h32, T_160 h108⟩
    have h110r : P_110.right A := T_100586_right ⟨h84r, P_110_of_isCSRing h92.1⟩
    have h81l : P_81.left A := (T_100991 ⟨h81r, h110r, h88⟩).2
    have h97l : P_97.left A := T_101028 ⟨h108, h81l, h88⟩
    have h24 : P_24 A := (T_100596.mpr (T_95 h23)).1
    have h97r : P_97.right A := T_100973_mirror ⟨h84r, T_100 h24, h97l⟩
    have h82r : P_82.right A := T_105_right.mpr ⟨h97r, h24⟩
    have h19 : P_19 A := T_101080_mirror ⟨h84r, h106, h82r⟩
    exact T_159 (R := Aᵐᵒᵖ) (T_91 (R := Aᵐᵒᵖ) (T_77.mp h19).2)
  · exact T_575 (R := Aᵐᵒᵖ) h100

end Local

section Main

variable {R : Type u} [Ring R]

/-- **Global form.** A ring that is left continuous, left FI-injective, left Ikeda–Nakayama,
semicommutative, and whose primitive central corners are left ACCP, is right simple-injective. -/
theorem P_107_right_of_corner_P_88 (h92 : P_92.left R) (h108 : P_108.left R)
    (h106 : P_106.left R) (h32 : P_32 R)
    (h88 : ∀ {e : R} (he : IsIdempotentElem e), (∀ x : R, e * x = x * e) →
      P_23 he.Corner → P_88.left he.Corner) : P_107.right R := by
  have h40 : P_40 R := fun e he x => (T_180_mul_self_of_semicommutative h32 he.eq x).1.symm.trans
    (T_180_mul_self_of_semicommutative h32 he.eq x).2
  refine P_107_right_of_corners h40 h92.1 fun {e} he he0 hprim => ?_
  have hc : ∀ x : R, e * x = x * e := h40 e he
  have : Nontrivial he.Corner := FiniteLocalRing.corner_nontrivial he he0
  have h92A : P_92.left he.Corner := left_corner_of_MP_100001 MP_100001_P_92 he hc h92
  have h23 : P_23 he.Corner := T_476 ⟨P_37_corner he hprim, T_133 (T_137 (Or.inl h92A))⟩
  exact P_107_right_of_local h23 h92A (left_corner_of_MP_100001 MP_100001_P_108 he hc h108)
    (left_corner_of_MP_100001 MP_100001_P_106 he hc h106) (MP_7_P_32 he h32) (h88 he hc h23)

end Main

end AbelianCSMinimalFactor

end DartLean
