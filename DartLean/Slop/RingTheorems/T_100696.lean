module

public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.RingProperties.P_81.Def
public import DartLean.Slop.RingProperties.P_95.Def
public import DartLean.Slop.Distributive.ArithmeticalCriterion
public import DartLean.Slop.QuasiFrobenius.MininjectiveKasch

@[expose] public section

universe u

namespace DartLean

/-! # `T_100696` — commutative ∧ Kasch ∧ arithmetical ⟹ principally injective

**Proof.**  Let `R` be commutative, Kasch and arithmetical.  A map `f : aR → R` is determined by
`x = f a`, and `y a = 0 ⟹ y x = 0`; it extends to `R` iff `x ∈ aR`.  So it suffices to show
`ann(a) ⊆ ann(x) ⟹ x ∈ aR`.  Suppose not: the colon ideal `I = {r | r x ∈ aR}` lies in a maximal
ideal `m`, and by Kasch `m = ann(z)` for some `z`.  Use the elementwise arithmetical criterion
(`ArithCriterion`: for all `a, b` there are `s + t = 1` with `s b ∈ aR`, `t a ∈ bR`):

* for `(a, x)`: `s x = u a`, `t a = v x`, `s + t = 1`.  Then `s ∈ I ⊆ m`, so `t ∉ m`; and
  `v x = t a ∈ aR`, so `v ∈ I ⊆ m`;
* for `(x, z)`: `s' z = u' x`, `t' x = v' z`, `s' + t' = 1`.
  - if `s' ∉ m`: `t a u' = v x u' = v s' z = 0` (as `v s' ∈ m`), so `t u' ∈ ann(a) ⊆ ann(x)`, so
    `0 = t u' x = t s' z`, i.e. `t s' ∈ m`, contradicting primality of `m`;
  - if `s' ∈ m`: `t' ∉ m`, and `t' t a = t' v x = v v' z = 0`, so `t' t ∈ ann(a) ⊆ ann(x)`, so
    `t' t ∈ I ⊆ m`, again a contradiction.

So `I = R` and `x ∈ aR`.  This is an elementwise version of the localization argument (each `R_m` is a chain ring with
nonzero socle).
Uncited: a search of DaRT's publications found no source
stating this rule.

Since `R` is commutative the sides are immaterial: `T_100696` uses DaRT's side code `2` (left)
for both Kasch and principal injectivity, and `T_100696_right` is the mirror.
-/

namespace KaschArithmetical

variable {R : Type u} [CommRing R]

/-- **Core of T_100696.**  In a commutative arithmetical ring in which every maximal ideal is the
annihilator of an element, `ann(a) ⊆ ann(x)` forces `x ∈ aR`. -/
theorem mem_span_of_ann_le (harith : ArithCriterion R)
    (hK : ∀ m : Ideal R, m.IsMaximal → ∃ z : R, ∀ y : R, y * z = 0 ↔ y ∈ m)
    {a x : R} (hx : ∀ y : R, y * a = 0 → y * x = 0) : x ∈ Ideal.span {a} := by
  set I : Ideal R := Submodule.comap (LinearMap.mulRight R x) (Ideal.span {a}) with hIdef
  have hI : ∀ r : R, r * x ∈ Ideal.span {a} → r ∈ I := fun r hr => by
    rw [hIdef, Submodule.mem_comap, LinearMap.mulRight_apply]
    exact hr
  by_cases htop : I = ⊤
  · have h1 : (1 : R) ∈ I := htop ▸ Submodule.mem_top
    rw [hIdef, Submodule.mem_comap, LinearMap.mulRight_apply, one_mul] at h1
    exact h1
  exfalso
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I htop
  obtain ⟨z, hz⟩ := hK m hm
  have hmp : m.IsPrime := hm.isPrime
  obtain ⟨s, t, u, v, hst, hsx, hta⟩ := harith a x
  have hs : s ∈ m := hIm (hI s (by rw [hsx]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self a)))
  have ht : t ∉ m := fun ht => hm.ne_top ((Ideal.eq_top_iff_one m).mpr (hst ▸ m.add_mem hs ht))
  have hv : v ∈ m := hIm (hI v (by rw [← hta]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self a)))
  obtain ⟨s', t', u', v', hst', hs'z, ht'x⟩ := harith x z
  by_cases hs' : s' ∈ m
  · have ht' : t' ∉ m := fun ht' =>
      hm.ne_top ((Ideal.eq_top_iff_one m).mpr (hst' ▸ m.add_mem hs' ht'))
    have hvv : v * v' * z = 0 := (hz _).mpr (Ideal.mul_mem_right _ _ hv)
    have h1 : (t' * t) * a = 0 := by linear_combination t' * hta + v * ht'x + hvv
    have h2 : (t' * t) * x = 0 := hx _ h1
    have h3 : t' * t ∈ m := hIm (hI _ (by rw [h2]; exact Submodule.zero_mem _))
    rcases hmp.mem_or_mem h3 with h | h
    · exact ht' h
    · exact ht h
  · have hvs : v * s' * z = 0 := (hz _).mpr (Ideal.mul_mem_right _ _ hv)
    have h1 : (t * u') * a = 0 := by linear_combination u' * hta - v * hs'z + hvs
    have h2 : (t * u') * x = 0 := hx _ h1
    have h3 : (t * s') * z = 0 := by linear_combination t * hs'z + h2
    rcases hmp.mem_or_mem ((hz _).mp h3) with h | h
    · exact ht h
    · exact hs' h

/-- Commutative Kasch ∧ arithmetical ⟹ every map `aR → R` extends to `R`. -/
theorem P_95_left (harith : ArithCriterion R) (h81 : P_81.left R) : P_95.left R := by
  intro a f
  have hK : ∀ m : Ideal R, m.IsMaximal → ∃ z : R, ∀ y : R, y * z = 0 ↔ y ∈ m := fun m hm => by
    obtain ⟨k, -, hk⟩ := MinInjKasch.exists_kasch_elem h81 hm
    exact ⟨k, hk⟩
  set x : R := f ⟨a, Ideal.mem_span_singleton_self a⟩ with hxdef
  have hfy : ∀ (r : R), f ⟨r * a, Ideal.mul_mem_left _ r (Ideal.mem_span_singleton_self a)⟩
      = r * x := fun r => by
    rw [hxdef, show (⟨r * a, Ideal.mul_mem_left _ r (Ideal.mem_span_singleton_self a)⟩ :
        Ideal.span {a}) = r • ⟨a, Ideal.mem_span_singleton_self a⟩ from Subtype.ext rfl,
      map_smul, smul_eq_mul]
  have hx : ∀ y : R, y * a = 0 → y * x = 0 := fun y hy => by
    rw [← hfy y]
    have : (⟨y * a, Ideal.mul_mem_left _ y (Ideal.mem_span_singleton_self a)⟩ :
        Ideal.span {a}) = 0 := Subtype.ext hy
    rw [this, map_zero]
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (mem_span_of_ann_le harith hK hx)
  refine ⟨LinearMap.mulRight R b, fun y hy => ?_⟩
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  rw [LinearMap.mulRight_apply, hfy r, ← hb, mul_assoc, mul_comm a b]

end KaschArithmetical

variable {R : Type u} [Ring R]

/-- **T_100696** (matching `T_100696/LOG.yaml`, side codes `0:1 ∧ 2:81 ∧ 0:159 ⟹ 2:95`):
*commutative ∧ Kasch ∧ arithmetical ⟹ principally injective.* -/
@[dart_ring_theorem]
theorem T_100696 : P_1 R ∧ P_81.left R ∧ P_159 R → P_95.left R := by
  rintro ⟨-, h81, hc, h159⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact KaschArithmetical.P_95_left (arithCriterion_of_distrib h159) h81

/-- **T_100696, right-handed version** (side codes `0:1 ∧ 3:81 ∧ 0:159 ⟹ 3:95`). -/
theorem T_100696_right : P_1 R ∧ P_81.right R ∧ P_159 R → P_95.right R := by
  rintro ⟨h1, h81, h159⟩
  have hc : IsMulCommutative R := h1
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact P_95.well_defined (RingEquiv.toOpposite R)
    (T_100696 ⟨h1, P_81.well_defined (RingEquiv.toOpposite R).symm h81, h159⟩)

end DartLean
