module

public import DartLean.RingProperties.P_40.Def
public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.RingProperties.P_33.Def
public import DartLean.Slop.Injectivity.SimpleInjective

public import DartLean.Slop.Annihilators.Singular

@[expose] public section

namespace DartLean

universe u

/-! # Abelian rings: two elementary criteria (T_100574, T_100575)

* `P_40_of_P_33_of_isBezout` (T_100574): an NI ring whose two-generated left ideals are principal is
  Abelian.  Only the closure of the nilpotents under left and right multiplication is used.
* `P_107_left_of_isLeftNonsingular_of_P_40` (T_100575): a left nonsingular Abelian ring is left
  simple-injective.
-/

variable {R : Type u} [Ring R]

/-- If `x = n * x` with `n` nilpotent then `x = 0`. -/
theorem eq_zero_of_eq_mul_of_isNilpotent {n x : R} (hn : IsNilpotent n) (hx : x = n * x) :
    x = 0 := by
  obtain ⟨k, hk⟩ := hn
  have : ∀ m : ℕ, x = n ^ m * x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, mul_assoc, ← hx, ← ih]
  rw [this k, hk, zero_mul]

/-- **Core of T_100574.**  Let `R` be a ring whose nilpotents are closed under left and right
multiplication and in which every two-generated left ideal is principal.  Then `e r (1 - e) = 0`
for every idempotent `e`.

Put `x = e r (1 - e)`, so `e x = x`, `x e = 0`.  Write `Re + Rx = Rg`, `g = a e + b x`, `e = c g`,
`x = d g`.  Then `0 = x e = d a e` and `e = e e = c a e`, so `(a e d)² = 0` and
`e d = c (a e d)` is nilpotent.  Finally `x = e x = e d g` and `g (1 - e) = b x`, so
`x = x (1 - e) = (e d b) x` with `e d b` nilpotent, whence `x = 0`. -/
theorem mul_mul_one_sub_eq_zero
    (hl : ∀ a r : R, IsNilpotent a → IsNilpotent (r * a))
    (hr : ∀ a r : R, IsNilpotent a → IsNilpotent (a * r))
    (hB : ∀ u v : R, (Ideal.span ({u, v} : Set R)).IsPrincipal)
    {e : R} (he : IsIdempotentElem e) (r : R) : e * r * (1 - e) = 0 := by
  set x := e * r * (1 - e) with hxdef
  have hee : e * e = e := he.eq
  have hex : e * x = x := by rw [hxdef, ← mul_assoc, ← mul_assoc, hee]
  have hxe : x * e = 0 := by
    rw [hxdef, mul_assoc, sub_mul, one_mul, hee, sub_self, mul_zero]
  have hxf : x * (1 - e) = x := by rw [mul_sub, mul_one, hxe, sub_zero]
  set I := Ideal.span ({e, x} : Set R)
  have hI := hB e x
  set g := Submodule.IsPrincipal.generator I
  have hgI : Ideal.span {g} = I := Submodule.IsPrincipal.span_singleton_generator I
  have hg : g ∈ I := Submodule.IsPrincipal.generator_mem I
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hg
  have heI : e ∈ Ideal.span {g} := hgI ▸ Ideal.subset_span (by simp)
  have hxI : x ∈ Ideal.span {g} := hgI ▸ Ideal.subset_span (by simp)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp heI
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hxI
  -- `g e = a e` and `g (1 - e) = b x`.
  have hge : g * e = a * e := by
    rw [← hab, add_mul, mul_assoc, hee, mul_assoc b, hxe, mul_zero, add_zero]
  have hgf : g * (1 - e) = b * x := by
    rw [← hab, add_mul, mul_assoc a, mul_sub, mul_one, hee, sub_self, mul_zero, zero_add,
      mul_assoc, hxf]
  -- `d a e = 0` and `c a e = e`.
  have hdae : d * (a * e) = 0 := by rw [← hge, ← mul_assoc, hd, hxe]
  have hcae : c * (a * e) = e := by rw [← hge, ← mul_assoc, hc, hee]
  -- `a e d` squares to zero, so `e d = c (a e d)` is nilpotent.
  have hnil1 : IsNilpotent (a * e * d) :=
    ⟨2, by rw [pow_two, mul_assoc (a * e) d, ← mul_assoc d, hdae, zero_mul, mul_zero]⟩
  have hnil2 : IsNilpotent (e * d) := by
    have := hl _ c hnil1
    rwa [← mul_assoc, ← mul_assoc, show c * a * e = e by rw [mul_assoc, hcae]] at this
  have hnil3 : IsNilpotent (e * d * b) := hr _ b hnil2
  refine eq_zero_of_eq_mul_of_isNilpotent hnil3 ?_
  calc x = x * (1 - e) := hxf.symm
    _ = e * d * g * (1 - e) := by rw [← hex, ← hd]; simp only [mul_assoc]
    _ = e * d * b * x := by rw [mul_assoc (e * d), hgf, ← mul_assoc]

/-- **T_100574.**  An NI ring in which every two-generated left ideal is principal (in particular a
left Bezout NI ring) is Abelian. -/
theorem P_40_of_P_33_of_span_pair (h33 : P_33 R)
    (hB : ∀ u v : R, (Ideal.span ({u, v} : Set R)).IsPrincipal) : P_40 R := by
  obtain ⟨-, hl, hr⟩ := h33
  intro e he y
  have h1 : e * y * (1 - e) = 0 := mul_mul_one_sub_eq_zero hl hr hB he y
  have h2 : (1 - e) * y * (1 - (1 - e)) = 0 := mul_mul_one_sub_eq_zero hl hr hB he.one_sub y
  rw [sub_sub_cancel] at h2
  have h1' : e * y = e * y * e := by
    rw [mul_sub, mul_one, sub_eq_zero] at h1; exact h1
  have h2' : y * e = e * y * e := by
    rw [sub_mul, sub_mul, one_mul, sub_eq_zero] at h2; exact h2
  rw [h1', h2']

/-- **T_100574**, left Bezout form. -/
theorem P_40_of_P_33_of_P_67_left (h33 : P_33 R) (h67 : P_67.left R) : P_40 R := by
  have : IsBezout R := h67
  exact P_40_of_P_33_of_span_pair h33 fun u v =>
    IsBezout.isPrincipal_of_FG _ (Submodule.fg_span (Set.toFinite _))

/-- **Core of T_100575.**  A left nonsingular Abelian ring is left simple-injective.

Let `f : T → R` have simple image `L` and pick `0 ≠ y ∈ L`, so `L = R y`.  As `y ≠ 0`, `l(y)` is
not essential: some `c ≠ 0` has `R c ∩ l(y) = 0`.  Then `c y ≠ 0`, so `y = s c y`; `e = s c`
satisfies `e y = y` and `(e² - e) y = 0` with `e² - e ∈ R c`, so `e` is idempotent, hence
central.  Every `w ∈ L` satisfies `w = w e = e w`, so `f t = e f t = f (e t) = f (t e)`.  If
`t e = 0` for all `t ∈ T` then `f = 0`.  Otherwise `t e ≠ 0` gives `t y ≠ 0`, so `y = u t y`, and
`e - u t e ∈ R c ∩ l(y) = 0` puts `e = u (e t) ∈ T`; then `f t = f (t e) = t f e`. -/
theorem P_107_left_of_isLeftNonsingular_of_P_40 (hns : IsLeftNonsingular R) (hab : P_40 R) :
    P_107.left R := by
  rw [P_107_left_iff]
  intro T f hs
  set L := LinearMap.range f
  -- Every nonzero element of the simple left ideal `L` generates it.
  have hgen : ∀ z ∈ L, z ≠ 0 → ∀ w ∈ L, ∃ s : R, w = s * z := by
    intro z hz hz0 w hw
    have hne : Submodule.span R {(⟨z, hz⟩ : L)} ≠ ⊥ := by
      rw [Ne, Submodule.span_singleton_eq_bot]
      exact fun h => hz0 (congrArg Subtype.val h)
    have htop := (eq_bot_or_eq_top (Submodule.span R {(⟨z, hz⟩ : L)})).resolve_left hne
    have hmem : (⟨w, hw⟩ : L) ∈ Submodule.span R {(⟨z, hz⟩ : L)} := htop ▸ Submodule.mem_top
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hmem
    exact ⟨s, (congrArg Subtype.val hs).symm⟩
  have : Nontrivial L := IsSimpleModule.nontrivial R L
  obtain ⟨⟨y, hyL⟩, hy0⟩ := exists_ne (0 : L)
  have hy0' : y ≠ 0 := fun h => hy0 (Subtype.ext h)
  -- `l(y)` is not essential.
  have hness : ¬ IsEssential (leftAnnihilator ({y} : Set R)) := fun h => hy0' (hns y h)
  simp only [IsEssential, not_forall, not_not, exists_prop] at hness
  obtain ⟨K, hK0, hKl⟩ := hness
  obtain ⟨c, hcK, hc0⟩ := (Submodule.ne_bot_iff K).mp hK0
  have hcan : ∀ r : R, r * c * y = 0 → r * c = 0 := by
    intro r hr
    have hm : r * c ∈ leftAnnihilator ({y} : Set R) ⊓ K :=
      ⟨mem_leftAnnihilator_singleton.mpr hr, K.smul_mem r hcK⟩
    rw [hKl] at hm
    exact hm
  have hcy0 : c * y ≠ 0 := fun h => hc0 (by simpa using hcan 1 (by simpa using h))
  obtain ⟨s, hs⟩ := hgen (c * y) (L.smul_mem c hyL) hcy0 y hyL
  obtain ⟨e, he⟩ : ∃ e, e = s * c := ⟨_, rfl⟩
  have hey : e * y = y := by rw [he, mul_assoc, ← hs]
  have hidem : IsIdempotentElem e := by
    have h0 : (s * c * s - s) * c = 0 := by
      refine hcan _ ?_
      have : (s * c * s - s) * c * y = s * c * (s * c * y) - s * c * y := by noncomm_ring
      rw [this, ← he, hey, hey, sub_self]
    rw [sub_mul, sub_eq_zero] at h0
    calc e * e = s * c * s * c := by rw [he]; noncomm_ring
      _ = e := by rw [h0, he]
  have hcen := hab e hidem
  have hye : y * e = y := by rw [← hcen, hey]
  have hwL : ∀ w ∈ L, e * w = w := by
    intro w hw
    by_cases hw0 : w = 0
    · rw [hw0, mul_zero]
    obtain ⟨s', rfl⟩ := hgen y hyL hy0' w hw
    rw [← mul_assoc, hcen s', mul_assoc, hey]
  -- `f t = f (t e)`.
  have hfte : ∀ (t : R) (ht : t ∈ T) (hte : t * e ∈ T), f ⟨t, ht⟩ = f ⟨t * e, hte⟩ := by
    intro t ht hte
    have h1 : (⟨t * e, hte⟩ : T) = e • (⟨t, ht⟩ : T) := Subtype.ext (by simp [hcen t])
    rw [h1, map_smul, smul_eq_mul, hwL _ (LinearMap.mem_range_self f _)]
  have hTe : ∀ t ∈ T, t * e ∈ T := fun t ht => by rw [← hcen t]; exact T.smul_mem e ht
  by_cases hcase : ∃ t ∈ T, t * e ≠ 0
  · obtain ⟨t, ht, hte0⟩ := hcase
    have hty : t * y ≠ 0 := by
      intro h
      apply hte0
      rw [he, ← mul_assoc]
      refine hcan _ ?_
      have : t * s * c * y = t * (s * c * y) := by noncomm_ring
      rw [this, ← he, hey, h]
    obtain ⟨u, hu⟩ := hgen (t * y) (L.smul_mem t hyL) hty y hyL
    have heq : e = u * (t * e) := by
      have h0 : (s - u * t * s) * c = 0 := by
        refine hcan _ ?_
        have : (s - u * t * s) * c * y = s * c * y - u * (t * (s * c * y)) := by noncomm_ring
        rw [this, ← he, hey, ← hu, sub_self]
      rw [sub_mul, sub_eq_zero] at h0
      calc e = s * c := he
        _ = u * t * s * c := h0
        _ = u * (t * e) := by rw [he]; noncomm_ring
    have heT : e ∈ T := by rw [heq]; exact T.smul_mem u (hTe t ht)
    refine ⟨f ⟨e, heT⟩, fun x hx => ?_⟩
    rw [hfte x hx (hTe x hx)]
    have : (⟨x * e, hTe x hx⟩ : T) = x • (⟨e, heT⟩ : T) := Subtype.ext rfl
    rw [this, map_smul, smul_eq_mul]
  · push Not at hcase
    refine ⟨0, fun x hx => ?_⟩
    rw [hfte x hx (hTe x hx), mul_zero]
    have : (⟨x * e, hTe x hx⟩ : T) = 0 := Subtype.ext (hcase x hx)
    rw [this, map_zero]

end DartLean
