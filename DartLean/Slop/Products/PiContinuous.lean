module

public import DartLean.Slop.Injectivity.Essential
public import DartLean.Slop.Products.PiChainConditions
public import Mathlib.LinearAlgebra.Isomorphisms

@[expose] public section

universe u v

namespace DartLean

/-! # The CS and C2 conditions in a product of rings

Shared infrastructure for the `MP_5`/`MP_6` (finite / arbitrary products) column,
supporting `P_92` ("continuous" `= C1 ∧ C2`) and reusable for `P_109`/`P_110`, which
have the same conjuncts.

The headline is that — unlike every chain condition met so far in this column — **both conjuncts
survive arbitrary products**, with no finiteness anywhere.  Three coordinatewise facts do all the
work, and each is proved by choosing one witness per coordinate:

* `PiCont.isCompl_pi` — `∏ᵢ Dᵢ` and `∏ᵢ D'ᵢ` are complementary as soon as each pair is.  The
  codisjointness half decomposes `x` coordinatewise, so no `∑ᵢ Pi.single i (x i)` (and hence no
  `Finite ι`) is needed.
* `PiCont.isEssentialIn_pi` — if `Nᵢ = proj N i` is essential in `Dᵢ` for every `i`, then `N`
  itself is essential in `∏ᵢ Dᵢ`.  The point is that a *nonzero* ideal `K ≤ ∏ᵢ Dᵢ` has a nonzero
  coordinate `xⱼ ∈ Dⱼ`, and the essentiality of `Nⱼ` inside `Dⱼ` produces `rⱼ` with
  `0 ≠ rⱼxⱼ ∈ Nⱼ`; multiplying `x` by `Pi.single j rⱼ` lands in `N ⊓ K`.
* `PiCont.isCompl_span_singleton_of_ann_eq` and `PiCont.spanEquiv_of_ann_eq` — a direct summand
  of `R` is `R d` for an idempotent `d`, and an ideal isomorphic to it is `R u` with
  `l.ann(u) = l.ann(d)`.  Since `l.ann` of a tuple **is** coordinatewise (`Pi.single` isolates a
  coordinate), the C2 hypothesis transfers to each factor and the resulting complements
  reassemble by `isCompl_pi`.

This is why `P_92` is the one property in this family that is `MP_6`-**true**: nothing in "continuous"
asks for a finiteness bound, and every ideal it quantifies over — a direct summand, or an ideal
isomorphic to one — is *principal*, so `PiIdeal.span_singleton_eq_pi` decomposes it even for an
infinite index type.
-/

namespace PiCont

variable {ι : Type u} {R : ι → Type v} [∀ i, Ring (R i)]

/-! ## Complements -/

/-- **Coordinatewise complements assemble.**  No finiteness: codisjointness is checked by
splitting each coordinate of `x` separately. -/
theorem isCompl_pi {D D' : ∀ i, Ideal (R i)} (h : ∀ i, IsCompl (D i) (D' i)) :
    IsCompl (Ideal.pi D) (Ideal.pi D') := by
  classical
  constructor
  · rw [disjoint_iff, eq_bot_iff]
    intro x hx
    have hx1 : ∀ i, x i ∈ D i := (Ideal.mem_pi _ _).mp hx.1
    have hx2 : ∀ i, x i ∈ D' i := (Ideal.mem_pi _ _).mp hx.2
    refine Ideal.mem_bot.mpr (funext fun i => ?_)
    have := (h i).disjoint
    rw [disjoint_iff, eq_bot_iff] at this
    simpa using this ⟨hx1 i, hx2 i⟩
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hsplit : ∀ i, ∃ p : R i × R i, p.1 ∈ D i ∧ p.2 ∈ D' i ∧ p.1 + p.2 = x i := by
      intro i
      have hx : x i ∈ D i ⊔ D' i := by
        rw [(h i).codisjoint.eq_top]
        exact Submodule.mem_top
      obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hx
      exact ⟨⟨y, z⟩, hy, hz, hyz⟩
    choose p hp1 hp2 hp3 using hsplit
    refine Submodule.mem_sup.mpr ⟨fun i => (p i).1, (Ideal.mem_pi _ _).mpr hp1,
      fun i => (p i).2, (Ideal.mem_pi _ _).mpr hp2, funext hp3⟩

/-! ## The `Ideal.pi` sublattice

`Ideal.pi` is a lattice embedding of `∀ i, Ideal (R i)` into `Ideal (∀ i, R i)` for **any** index
type.  Only the surjectivity of this embedding needs `Finite ι` (`PiIdeal.pi_proj_eq`); the three
facts below never do.  `pi_sup` is the same coordinatewise-splitting argument as `isCompl_pi`'s
codisjointness half. -/

theorem pi_inf (A B : ∀ i, Ideal (R i)) :
    Ideal.pi A ⊓ Ideal.pi B = Ideal.pi (fun i => A i ⊓ B i) := by
  ext x
  simp only [Submodule.mem_inf, Ideal.mem_pi]
  exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

/-- **Sums of coordinate ideals assemble.**  No finiteness: each coordinate of `x` is split on its
own, and the two halves are collected by `choose`. -/
theorem pi_sup (A B : ∀ i, Ideal (R i)) :
    Ideal.pi A ⊔ Ideal.pi B = Ideal.pi (fun i => A i ⊔ B i) := by
  classical
  refine le_antisymm (sup_le ?_ ?_) fun x hx => ?_
  · exact fun x hx => (Ideal.mem_pi _ _).mpr fun i =>
      Submodule.mem_sup_left ((Ideal.mem_pi _ _).mp hx i)
  · exact fun x hx => (Ideal.mem_pi _ _).mpr fun i =>
      Submodule.mem_sup_right ((Ideal.mem_pi _ _).mp hx i)
  · have hsplit : ∀ i, ∃ p : R i × R i, p.1 ∈ A i ∧ p.2 ∈ B i ∧ p.1 + p.2 = x i := by
      intro i
      obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp ((Ideal.mem_pi _ _).mp hx i)
      exact ⟨⟨y, z⟩, hy, hz, hyz⟩
    choose p hp1 hp2 hp3 using hsplit
    exact Submodule.mem_sup.mpr ⟨fun i => (p i).1, (Ideal.mem_pi _ _).mpr hp1,
      fun i => (p i).2, (Ideal.mem_pi _ _).mpr hp2, funext hp3⟩

/-- `Ideal.pi` is injective at `⊥`: a nonzero coordinate ideal is witnessed inside the product by
`Pi.single i y`, which needs no finiteness. -/
theorem pi_eq_bot_iff (A : ∀ i, Ideal (R i)) : Ideal.pi A = ⊥ ↔ ∀ i, A i = ⊥ := by
  classical
  refine ⟨fun h i => eq_bot_iff.mpr fun y hy => ?_, fun h => by
    rw [show A = (fun i => (⊥ : Ideal (R i))) from funext h]; exact PiIdeal.pi_bot⟩
  have hmem : (Pi.single i y : ∀ j, R j) ∈ Ideal.pi A := by
    refine (Ideal.mem_pi _ _).mpr fun j => ?_
    by_cases hj : j = i
    · subst hj; simpa using hy
    · simp [Pi.single_eq_of_ne hj]
  rw [h, Ideal.mem_bot] at hmem
  simpa using congrFun hmem i

/-! ## Essentiality -/

open PiIdeal in
/-- **Coordinatewise essentiality assembles.**  If the `i`-th coordinate ideal of `N` is essential
in `D i` for every `i`, then `N` is essential in `∏ᵢ D i`.  No finiteness. -/
theorem isEssentialIn_pi {N : Ideal (∀ i, R i)} {D : ∀ i, Ideal (R i)}
    (h : ∀ i, IsEssentialIn (proj N i) (D i)) :
    IsEssentialIn N (Ideal.pi D) := by
  classical
  refine ⟨fun x hx => (Ideal.mem_pi _ _).mpr fun i =>
      (h i).le (mem_proj_iff.mpr ⟨x, hx, rfl⟩), fun K hKD hK0 hbot => ?_⟩
  obtain ⟨x, hxK, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK0
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra hcon
    exact hx0 (funext fun j => not_not.mp fun hjj => hcon ⟨j, hjj⟩)
  -- `R j · x j` is a nonzero ideal inside `D j`, so it meets `proj N j`.
  have hspan_le : Ideal.span ({x j} : Set (R j)) ≤ D j := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact (Ideal.mem_pi _ _).mp (hKD hxK) j
  have hspan_ne : Ideal.span ({x j} : Set (R j)) ≠ ⊥ := fun hb =>
    hj (by simpa using (Submodule.span_singleton_eq_bot).mp hb)
  obtain ⟨z, hz, hz0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot ((h j).2 _ hspan_le hspan_ne)
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hz.2
  -- `Pi.single j r * x = Pi.single j z` lies in both `N` and `K`.
  have hprod : (Pi.single j r : ∀ i, R i) * x = Pi.single j z := by
    funext i
    by_cases hi : i = j
    · subst hi; simpa using hr
    · simp [hi]
  have hmemK : (Pi.single j z : ∀ i, R i) ∈ K :=
    hprod ▸ Ideal.mul_mem_left (I := K) _ hxK
  have hmemN : (Pi.single j z : ∀ i, R i) ∈ N := by
    obtain ⟨y, hyN, hy⟩ := mem_proj_iff.mp hz.1
    have : (Pi.single j (1 : R j) : ∀ i, R i) * y = Pi.single j z := by
      funext i
      by_cases hi : i = j
      · subst hi; simp [hy]
      · simp [hi]
    exact this ▸ N.mul_mem_left _ hyN
  have : (Pi.single j z : ∀ i, R i) = 0 := by
    have := hbot ▸ (Submodule.mem_inf.mpr ⟨hmemN, hmemK⟩)
    simpa using this
  exact hz0 (by simpa using congrFun this j)

/-! ## Principal ideals with equal annihilators -/

section Ann

variable {S : Type*} [Ring S]

theorem range_toSpanSingleton (x : S) :
    LinearMap.range (LinearMap.toSpanSingleton S S x) = Ideal.span ({x} : Set S) := by
  ext b
  simp [LinearMap.mem_range, LinearMap.toSpanSingleton_apply, smul_eq_mul,
    Ideal.mem_span_singleton', eq_comm]

/-- Two principal left ideals with the same left annihilator are isomorphic: both are
`S ⧸ l.ann`. -/
theorem spanEquiv_of_ann_eq {x y : S}
    (h : ∀ a : S, a * x = 0 ↔ a * y = 0) :
    Nonempty (↥(Ideal.span ({x} : Set S)) ≃ₗ[S] ↥(Ideal.span ({y} : Set S))) := by
  have hker : LinearMap.ker (LinearMap.toSpanSingleton S S x)
      = LinearMap.ker (LinearMap.toSpanSingleton S S y) := by
    ext a
    simpa [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul] using h a
  have ex : (S ⧸ LinearMap.ker (LinearMap.toSpanSingleton S S x))
      ≃ₗ[S] ↥(Ideal.span ({x} : Set S)) :=
    (LinearMap.quotKerEquivRange _).trans (LinearEquiv.ofEq _ _ (range_toSpanSingleton x))
  have ey : (S ⧸ LinearMap.ker (LinearMap.toSpanSingleton S S y))
      ≃ₗ[S] ↥(Ideal.span ({y} : Set S)) :=
    (LinearMap.quotKerEquivRange _).trans (LinearEquiv.ofEq _ _ (range_toSpanSingleton y))
  exact ⟨ex.symm.trans ((Submodule.quotEquivOfEq _ _ hker).trans ey)⟩

/-- A direct summand of `S` (as a left module over itself) is `S d` for an idempotent `d`. -/
theorem exists_idempotent_of_isCompl {D D' : Ideal S} (h : IsCompl D D') :
    ∃ d : S, IsIdempotentElem d ∧ D = Ideal.span ({d} : Set S) ∧
      ∀ a : S, a * d = 0 ↔ a ∈ D' := by
  have h1 : (1 : S) ∈ D ⊔ D' := by rw [h.codisjoint.eq_top]; exact Submodule.mem_top
  obtain ⟨d, hd, d', hd', hsum⟩ := Submodule.mem_sup.mp h1
  have hdisj : ∀ z : S, z ∈ D → z ∈ D' → z = 0 := by
    intro z hz hz'
    have hdd := h.disjoint
    rw [disjoint_iff, eq_bot_iff] at hdd
    simpa using hdd ⟨hz, hz'⟩
  have hsplit : ∀ x : S, x * d + x * d' = x := fun x => by rw [← mul_add, hsum, mul_one]
  -- every `x ∈ D` is fixed by right multiplication by `d`
  have hfix : ∀ x ∈ D, x * d = x := by
    intro x hx
    have hxd' : x * d' = 0 := by
      refine hdisj _ ?_ (Ideal.mul_mem_left D' x hd')
      rw [eq_sub_of_add_eq' (hsplit x)]
      exact D.sub_mem hx (Ideal.mul_mem_left D x hd)
    have := hsplit x
    rw [hxd', add_zero] at this
    exact this
  -- and every `x ∈ D'` is killed by it
  have hkill : ∀ x ∈ D', x * d = 0 := by
    intro x hx
    refine hdisj _ (Ideal.mul_mem_left D x hd) ?_
    rw [eq_sub_of_add_eq (hsplit x)]
    exact D'.sub_mem hx (Ideal.mul_mem_left D' x hd')
  refine ⟨d, hfix d hd, ?_, fun a => ⟨fun ha => ?_, fun ha => hkill a ha⟩⟩
  · refine le_antisymm (fun x hx => Ideal.mem_span_singleton'.mpr ⟨x, hfix x hx⟩) ?_
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hd
  · have := hsplit a
    rw [ha, zero_add] at this
    exact this ▸ Ideal.mul_mem_left D' a hd'

end Ann

/-! ## The annihilator of a tuple is coordinatewise -/

/-- If two elements of a product have the same left annihilator, so do their coordinates:
`Pi.single i` isolates one coordinate.  No finiteness. -/
theorem coord_ann_eq {u d : ∀ i, R i} (h : ∀ a : ∀ i, R i, a * u = 0 ↔ a * d = 0) (i : ι)
    (c : R i) : c * u i = 0 ↔ c * d i = 0 := by
  classical
  have hs := h (Pi.single i c)
  rw [DartLean.PiIdeal.mul_eq_zero_iff_forall, DartLean.PiIdeal.mul_eq_zero_iff_forall] at hs
  constructor
  · intro hc
    have := (hs.mp fun j => by
      by_cases hj : j = i
      · subst hj; simpa using hc
      · simp [hj]) i
    simpa using this
  · intro hc
    have := (hs.mpr fun j => by
      by_cases hj : j = i
      · subst hj; simpa using hc
      · simp [hj]) i
    simpa using this

/-! ## The CS condition itself -/

/-- **An arbitrary product of CS rings is CS.**  Extracted from `MP_6_P_92`'s C1 half so that
`P_109` and `P_110` can cite it directly: build the summand coordinatewise from each factor's CS
condition applied to `proj N i`, then reassemble with `isCompl_pi` and `isEssentialIn_pi`.  No
finiteness — a *general* ideal `N` never has to decompose, only its projections are used. -/
theorem isCSRing_pi (h : ∀ i, IsCSRing (R i)) : IsCSRing (∀ i, R i) := by
  classical
  intro N
  choose D hD using fun i => h i (PiIdeal.proj N i)
  choose D' hD' using fun i => (hD i).1
  exact ⟨Ideal.pi D, ⟨Ideal.pi D', isCompl_pi hD'⟩, isEssentialIn_pi fun i => (hD i).2⟩

end PiCont

end DartLean
