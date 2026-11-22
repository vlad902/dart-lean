module

public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Tactic.NoncommRing
public import DartLean.Slop.Divisibility.ACCPChain

@[expose] public section

universe u

namespace DartLean

/-!
# Atomicity of one-sided principal ideal domains, and the atom-length induction

Ring-theoretic input for **[JLL09] Corollary 3.3** — S. K. Jain, T. Y. Lam and A. Leroy,
*Ore extensions and V-domains*, Contemp. Math. **480** (2009), 263–288 — which says that an
**atomic** left and right principal ideal domain is a left V-domain iff it is a right V-domain.
Nothing here mentions V-rings or injectivity: this file provides the two purely multiplicative
ingredients.

Everything is **left-handed** in the repo's sense: `Ideal R = Submodule R R` is the lattice of
*left* ideals, `IsPrincipalIdealRing R` means every *left* ideal is principal, and a right-handed
statement is the corresponding left-handed one at `Rᵐᵒᵖ`.

## Main results

* `DartLean.exists_irreducible_span_eq_of_isMaximal` — **every nonzero maximal left ideal of a
  left principal ideal domain is `R p` for an atom `p`** (and conversely `R ↦ R p` is how the
  simple left modules `R ⧸ R p` arise).  The hypothesis `M ≠ ⊥` cannot be dropped: in a division
  ring `⊥` is a maximal left ideal and there are no atoms at all.
* `DartLean.isAtomicRing_of_wellFoundedGT_isPrincipal_op` — **a domain that is a left principal
  ideal ring and has ACC on principal right ideals is atomic**, i.e. every nonzero nonunit is a
  finite product of atoms.  `DartLean.isAtomicRing_of_isPrincipalIdealRing_op` specialises this
  to a two-sided principal ideal domain, which is the hypothesis [JLL09] Cor. 3.3 hands us.
* `DartLean.hasFullSums_of_irreducible` — **[JLL09] Thm. 3.2, (iii) ⟹ (iv)** (p. 4): in an atomic
  ring, if `R = R p + g R` for every atom `p` and every nonzero `g`, then `R = R f + g R` for all
  nonzero `f, g`.
* `DartLean.hasFullSums_op_iff` — `HasFullSums Rᵐᵒᵖ ↔ HasFullSums R`.  This is the reason
  condition (iv) is the right bridge for Cor. 3.3: as a *family* of statements it is literally
  `ᵐᵒᵖ`-invariant, so no mirroring argument is needed anywhere.

## ⚠ The commutative "ACCP ⟹ atomic" argument does **not** transcribe

In a commutative ring one proves atomicity from ACC on principal ideals by splitting a bad
element `a = b c` and observing that *both* `(b)` and `(c)` strictly contain `(a)`.
Noncommutatively, `a = b * c` gives `R a ⊆ R c` and `a R ⊆ b R` — but **not** `R a ⊆ R b`, so the
one-sided chain one can actually build out of a factorization jumps sides.  The proof below
therefore does not split off an arbitrary factor: it peels off a *maximal* left ideal
`R a ⊆ M = R q` (`q` an atom) writing `a = a' * q`, and the resulting chain
`a R ⊊ a' R ⊊ a'' R ⊊ ⋯` is a chain of principal **right** ideals — which is why the hypothesis is
ACC on the principal *right* ideals even though "principal ideal ring" is used on the *left*.

## Relation to DART

`DartLean.IsAtomicRing R` is, verbatim, the second conjunct of `P_124` ("atomic domain",
`DartLean/Slop/RingProperties/P_124/Def.lean`), which DART only records for commutative rings
(`.ofCommRingProperty`); `IsDomain R ∧ IsAtomicRing R` is the noncommutative reading of that
property.  The ACC hypothesis `WellFoundedGT {I : Ideal Rᵐᵒᵖ // I.IsPrincipal}` is `P_88.right R`
("ACC principal on the right").
-/

section Atoms

variable {M : Type u} [Monoid M]

/-- `a` is a finite product of atoms (`Irreducible` elements), listed in order.  In a
noncommutative monoid the order matters, so this is an existential over a `List`; Mathlib's
`UniqueFactorizationMonoid`/`WfDvdMonoid` machinery is commutative-only and is not reused.

The empty list is allowed, so units (indeed exactly the elements of the form `1`) are covered by
the empty product; the definition is only used for nonzero nonunits. -/
def IsProductOfAtoms (a : M) : Prop :=
  ∃ l : List M, (∀ p ∈ l, Irreducible p) ∧ l.prod = a

theorem IsProductOfAtoms.of_irreducible {p : M} (hp : Irreducible p) : IsProductOfAtoms p :=
  ⟨[p], by simpa using hp, by simp⟩

theorem IsProductOfAtoms.mul_irreducible {a p : M} (ha : IsProductOfAtoms a)
    (hp : Irreducible p) : IsProductOfAtoms (a * p) := by
  obtain ⟨l, hl, rfl⟩ := ha
  refine ⟨l ++ [p], ?_, by simp⟩
  intro b hb
  rcases List.mem_append.1 hb with hb | hb
  · exact hl b hb
  · rw [List.mem_singleton.1 hb]; exact hp

end Atoms

/-- **Atomic ring**: every nonzero nonunit is a finite product of atoms.  Together with
`IsDomain R` this is the noncommutative form of DART's `PROP_000124` ("atomic domain"). -/
def IsAtomicRing (R : Type u) [Ring R] : Prop :=
  ∀ a : R, a ≠ 0 → ¬ IsUnit a → IsProductOfAtoms a

section PID

variable {R : Type u} [Ring R]

/-- In a domain, `R a = R` iff `a` is a unit: a left inverse in a domain is two-sided
(`IsUnit.of_mul_eq_one_right`, available because a cancellative monoid with zero is
Dedekind-finite). -/
theorem span_singleton_eq_top_iff_isUnit [IsDomain R] {a : R} :
    Ideal.span ({a} : Set R) = ⊤ ↔ IsUnit a := by
  constructor
  · intro h
    have h1 : (1 : R) ∈ Ideal.span ({a} : Set R) := h ▸ Submodule.mem_top
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h1
    exact IsUnit.of_mul_eq_one_right r (by simpa [smul_eq_mul] using hr)
  · rintro ⟨u, rfl⟩
    refine (Ideal.eq_top_iff_one _).2 (Submodule.mem_span_singleton.2 ⟨(↑u⁻¹ : R), ?_⟩)
    simp

/-- **Every nonzero maximal left ideal of a left principal ideal domain is `R p` with `p` an
atom.**  Consequently the simple left `R`-modules are exactly the `R ⧸ R p` for atoms `p`.

`M ≠ ⊥` is needed: over a division ring `⊥` *is* a maximal left
ideal, and a division ring has no irreducible elements.  Conversely, if `R` is a domain with a
nonzero nonunit then no maximal left ideal is `⊥`, so the hypothesis is automatic in the only
case of interest (see `exists_irreducible_mul_of_not_isUnit`). -/
theorem exists_irreducible_span_eq_of_isMaximal [IsDomain R] [IsPrincipalIdealRing R]
    {M : Ideal R} (hM : M.IsMaximal) (hM0 : M ≠ ⊥) :
    ∃ p : R, Irreducible p ∧ M = Ideal.span ({p} : Set R) := by
  obtain ⟨p, hp⟩ := Submodule.IsPrincipal.principal M
  have hpne : ¬ IsUnit p := by
    intro hu
    exact hM.ne_top (by rw [hp]; exact span_singleton_eq_top_iff_isUnit.2 hu)
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact hM0 (by simpa [Submodule.span_zero_singleton] using hp)
  refine ⟨p, ⟨hpne, ?_⟩, hp⟩
  intro s t hst
  -- `R p ≤ R t`, so by maximality either `R t = R` (and `t` is a unit) or `R t = R p`.
  have hle : M ≤ Ideal.span ({t} : Set R) := by
    rw [hp, Ideal.span_le, Set.singleton_subset_iff]
    exact Submodule.mem_span_singleton.2 ⟨s, by simpa [smul_eq_mul] using hst.symm⟩
  by_cases htop : Ideal.span ({t} : Set R) = ⊤
  · exact Or.inr (span_singleton_eq_top_iff_isUnit.1 htop)
  · refine Or.inl ?_
    have heq : M = Ideal.span ({t} : Set R) := hM.eq_of_le htop hle
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact hp0 (by simpa using hst)
    have htmem : t ∈ M := by
      rw [heq]; exact Submodule.mem_span_singleton_self t
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (hp ▸ htmem)
    have hrs : r * s = 1 := by
      have : (r * s - 1) * t = 0 := by
        rw [sub_mul, one_mul, mul_assoc, ← hst]
        simpa [smul_eq_mul] using hr.symm ▸ (sub_self t)
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right ht0)
    exact IsUnit.of_mul_eq_one_right r hrs

/-- A nonzero nonunit of a left principal ideal domain factors as `a = b * p` with `p` an atom:
take a maximal left ideal `R a ⊆ M = R p`. -/
theorem exists_irreducible_mul_of_not_isUnit [IsDomain R] [IsPrincipalIdealRing R] {a : R}
    (ha0 : a ≠ 0) (hu : ¬ IsUnit a) : ∃ b p : R, Irreducible p ∧ a = b * p := by
  obtain ⟨M, hM, hle⟩ :=
    Ideal.exists_le_maximal (Ideal.span ({a} : Set R)) (fun h => hu (span_singleton_eq_top_iff_isUnit.1 h))
  have hamem : a ∈ M := hle (Submodule.mem_span_singleton_self a)
  have hM0 : M ≠ ⊥ := fun h => ha0 (by simpa [h] using hamem)
  obtain ⟨p, hp, hMp⟩ := exists_irreducible_span_eq_of_isMaximal hM hM0
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 (hMp ▸ hamem)
  exact ⟨b, p, hp, by simpa [smul_eq_mul] using hb.symm⟩

/-- One step of the descent: a *bad* element (nonzero, nonunit, not a product of atoms) `a`
factors as `a = b * q` with `b` again bad, and `b R` **strictly** contains `a R`. -/
private theorem exists_bad_factor [IsDomain R] [IsPrincipalIdealRing R] {a : R}
    (ha0 : a ≠ 0) (hu : ¬ IsUnit a) (hnp : ¬ IsProductOfAtoms a) :
    ∃ b : R, (b ≠ 0 ∧ ¬ IsUnit b ∧ ¬ IsProductOfAtoms b) ∧ (∃ q : R, a = b * q) ∧
      ∀ r : R, b ≠ a * r := by
  obtain ⟨b, q, hq, rfl⟩ := exists_irreducible_mul_of_not_isUnit ha0 hu
  have hb0 : b ≠ 0 := by rintro rfl; simp at ha0
  have hbu : ¬ IsUnit b := by
    rintro ⟨u, rfl⟩
    exact hnp (IsProductOfAtoms.of_irreducible ((irreducible_units_mul u).2 hq))
  have hbnp : ¬ IsProductOfAtoms b := fun h => hnp (h.mul_irreducible hq)
  refine ⟨b, ⟨hb0, hbu, hbnp⟩, ⟨q, rfl⟩, ?_⟩
  intro r hr
  -- `b = (b * q) * r` would make `q` right-invertible, hence a unit.
  have : b * (q * r) = b * 1 := by rw [mul_one, ← mul_assoc]; exact hr.symm
  exact hq.not_isUnit (IsUnit.of_mul_eq_one r (mul_left_cancel₀ hb0 this))

/-- **A left principal ideal domain with ACC on principal right ideals is atomic.**

The ACC hypothesis is exactly `P_88.right R` (ACC on principal ideals of `Rᵐᵒᵖ`, i.e. on principal
right ideals of `R`); see the module docstring for why the chain that appears is a right-hand one
even though principality is used on the left. -/
theorem isAtomicRing_of_wellFoundedGT_isPrincipal_op [IsDomain R] [IsPrincipalIdealRing R]
    (hacc : WellFoundedGT {I : Ideal Rᵐᵒᵖ // Submodule.IsPrincipal I}) : IsAtomicRing R := by
  by_contra hcon
  obtain ⟨a₀, ha₀0, ha₀u, ha₀np⟩ : ∃ a : R, a ≠ 0 ∧ ¬ IsUnit a ∧ ¬ IsProductOfAtoms a := by
    simpa [IsAtomicRing, not_forall] using hcon
  -- The bad elements, with the descent step packaged as a function.
  have hstep : ∀ s : {a : R // a ≠ 0 ∧ ¬ IsUnit a ∧ ¬ IsProductOfAtoms a},
      ∃ t : {a : R // a ≠ 0 ∧ ¬ IsUnit a ∧ ¬ IsProductOfAtoms a},
        (∃ q : R, (s : R) = (t : R) * q) ∧ ∀ r : R, (t : R) ≠ (s : R) * r := by
    rintro ⟨s, hs0, hsu, hsnp⟩
    obtain ⟨b, hb, hq, hstrict⟩ := exists_bad_factor hs0 hsu hsnp
    exact ⟨⟨b, hb⟩, hq, hstrict⟩
  choose f hf₁ hf₂ using hstep
  set c : ℕ → {a : R // a ≠ 0 ∧ ¬ IsUnit a ∧ ¬ IsProductOfAtoms a} :=
    fun n => f^[n] ⟨a₀, ha₀0, ha₀u, ha₀np⟩ with hc
  have hcsucc : ∀ n, c (n + 1) = f (c n) := fun n => Function.iterate_succ_apply' f n _
  refine not_wellFoundedGT_isPrincipal_of_span_chain (R := Rᵐᵒᵖ)
    (fun n => MulOpposite.op ((c n : R))) ?_ ?_ hacc
  · intro n
    obtain ⟨q, hq⟩ := hf₁ (c n)
    refine Submodule.mem_span_singleton.2 ⟨MulOpposite.op q, ?_⟩
    rw [smul_eq_mul, ← MulOpposite.op_mul, hcsucc n]
    exact congrArg MulOpposite.op hq.symm
  · intro n hmem
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hmem
    refine hf₂ (c n) r.unop ?_
    rw [← hcsucc n]
    have := congrArg MulOpposite.unop hr
    simpa [smul_eq_mul] using this.symm

/-- **A two-sided principal ideal domain is atomic.**  This is the form [JLL09] Cor. 3.3 uses:
`R` is an atomic left and right principal ideal domain, and atomicity is automatic. -/
theorem isAtomicRing_of_isPrincipalIdealRing_op [IsDomain R] [IsPrincipalIdealRing R]
    [IsPrincipalIdealRing Rᵐᵒᵖ] : IsAtomicRing R :=
  isAtomicRing_of_wellFoundedGT_isPrincipal_op inferInstance

end PID

section FullSum

variable {R : Type u} [Ring R]

/-- **[JLL09] Thm. 3.2 (iv)** for a single pair: the additive subgroup `R f + g R` is all of `R`,
spelled elementwise.  `R f` is a left ideal and `g R` a right ideal, so their sum is only an
additive subgroup and the elementwise phrasing is the frictionless one. -/
def IsFullSum (f g : R) : Prop := ∀ x : R, ∃ u v : R, x = u * f + g * v

/-- **[JLL09] Thm. 3.2 (iv)**: `R f + g R = R` for all nonzero `f, g`. -/
def HasFullSums (R : Type u) [Ring R] : Prop :=
  ∀ f g : R, f ≠ 0 → g ≠ 0 → IsFullSum f g

/-- Sanity check on the choice of (iv) as the bridge for Cor. 3.3: at `Rᵐᵒᵖ`, condition (iv)
literally reads `f R + R g = R`. -/
example (f g : R) :
    IsFullSum (MulOpposite.op f) (MulOpposite.op g) ↔ ∀ x : R, ∃ u v : R, x = f * u + v * g := by
  constructor
  · intro h x
    obtain ⟨u, v, huv⟩ := h (MulOpposite.op x)
    exact ⟨u.unop, v.unop, by simpa using congrArg MulOpposite.unop huv⟩
  · intro h x
    obtain ⟨u, v, huv⟩ := h x.unop
    exact ⟨MulOpposite.op u, MulOpposite.op v, by
      apply MulOpposite.unop_injective; simpa using huv⟩

/-- **Condition (iv) is `ᵐᵒᵖ`-invariant.**  At `Rᵐᵒᵖ` the family `{R f + g R = R : f, g ≠ 0}`
becomes `{f R + R g = R : f, g ≠ 0}`, which is the same family after swapping the names of `f`
and `g`.  This is what makes [JLL09] Cor. 3.3 a formal consequence of "(ii) ⟺ (iv)" applied at
`R` and at `Rᵐᵒᵖ`, with no mirroring argument. -/
theorem hasFullSums_op_iff : HasFullSums Rᵐᵒᵖ ↔ HasFullSums R := by
  constructor
  · intro h f g hf hg x
    obtain ⟨U, V, hUV⟩ := h (MulOpposite.op g) (MulOpposite.op f)
      (by simpa using hg) (by simpa using hf) (MulOpposite.op x)
    have h' := congrArg MulOpposite.unop hUV
    simp only [MulOpposite.unop_add, MulOpposite.unop_mul, MulOpposite.unop_op] at h'
    exact ⟨V.unop, U.unop, by rw [h']; exact add_comm _ _⟩
  · intro h F G hF hG X
    obtain ⟨u, v, huv⟩ := h G.unop F.unop
      (fun h0 => hG (MulOpposite.unop_injective h0)) (fun h0 => hF (MulOpposite.unop_injective h0))
      X.unop
    refine ⟨MulOpposite.op v, MulOpposite.op u, MulOpposite.unop_injective ?_⟩
    simp only [MulOpposite.unop_add, MulOpposite.unop_mul, MulOpposite.unop_op]
    rw [huv]; exact add_comm _ _

/-- `R f + g R = R` whenever `f` is a unit (then already `R f = R`). -/
theorem isFullSum_of_isUnit {f : R} (hf : IsUnit f) (g : R) : IsFullSum f g := by
  obtain ⟨u, rfl⟩ := hf
  exact fun x => ⟨x * (↑u⁻¹ : R), 0, by simp [mul_assoc]⟩

/-- The induction on atom length behind [JLL09] Thm. 3.2, (iii) ⟹ (iv), p. 4.  Fix `g`; if
`R = R p + g R` for every atom `p`, then `R = R (p₁ ⋯ pₙ) + g R`: writing `x = u * (p₂ ⋯ pₙ) + g v`
by induction and `u = a p₁ + g b` by hypothesis gives
`x = a (p₁ ⋯ pₙ) + g (b p₂ ⋯ pₙ + v)`.

The set-level statement is what makes this work — knowing only `1 ∈ R p + g R` would not let one
right-multiply by the tail of the factorization. -/
theorem IsFullSum.list_prod {g : R} (h : ∀ p : R, Irreducible p → IsFullSum p g) :
    ∀ l : List R, (∀ p ∈ l, Irreducible p) → IsFullSum l.prod g := by
  intro l
  induction l with
  | nil => intro _; simpa using isFullSum_of_isUnit isUnit_one g
  | cons p l ih =>
    intro hl x
    obtain ⟨u, v, hx⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) x
    obtain ⟨a, b, hu⟩ := h p (hl p List.mem_cons_self) u
    refine ⟨a, b * l.prod + v, ?_⟩
    rw [List.prod_cons, hx, hu]
    noncomm_ring

/-- **[JLL09] Thm. 3.2, (iii) ⟹ (iv)** (p. 4).  In an atomic ring, if `R = R p + g R` for every
atom `p` and every nonzero `g`, then `R = R f + g R` for *all* nonzero `f, g`.

No domain hypothesis is needed: atomicity plus the atom case is all the induction uses. -/
theorem hasFullSums_of_irreducible (hat : IsAtomicRing R)
    (h : ∀ p g : R, Irreducible p → g ≠ 0 → IsFullSum p g) : HasFullSums R := by
  intro f g hf hg
  by_cases hu : IsUnit f
  · exact isFullSum_of_isUnit hu g
  · obtain ⟨l, hl, rfl⟩ := hat f hf hu
    exact IsFullSum.list_prod (fun p hp => h p g hp hg) l hl

/-- The packaged form for [JLL09] Cor. 3.3: over a two-sided principal ideal domain, the atom case
of (iv) already gives (iv) in full. -/
theorem hasFullSums_of_irreducible_of_isPrincipalIdealRing [IsDomain R] [IsPrincipalIdealRing R]
    [IsPrincipalIdealRing Rᵐᵒᵖ] (h : ∀ p g : R, Irreducible p → g ≠ 0 → IsFullSum p g) :
    HasFullSums R :=
  hasFullSums_of_irreducible isAtomicRing_of_isPrincipalIdealRing_op h

end FullSum

end DartLean
