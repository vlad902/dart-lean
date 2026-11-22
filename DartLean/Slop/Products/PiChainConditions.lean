module

public import DartLean.Slop.Annihilators.Annihilator
public import DartLean.Slop.Products.PiIdealLattice

@[expose] public section

universe u v

namespace DartLean

/-! # Chain conditions in a product of rings

Shared infrastructure for the `MP_5`/`MP_6` (finite / arbitrary products) column
(semiprimary / perfect / uniform dimension / Goldie / ACC-principal / ACC- and DCC-annihilator /
linearly compact / semi-Noetherian).

Every property in this family is a chain- or finiteness-condition on some sublattice of `Ideal R`,
and every one of them splits the same way: **`MP_5` true, `MP_6` false**.  Both halves are
mechanical once the following three ingredients are available, and they are what this file
supplies.

* **`Ideal (∀ i, R i) ≃o ∀ i, Ideal (R i)` for finite `ι`** — this is `PiIdeal.pi_proj_eq` from
  `DartLean/Slop/Products/PiIdealLattice.lean`.  It is what makes the `MP_5` direction a
  coordinatewise argument, and its failure for infinite `ι` (the finitely supported elements of
  `∏_ℕ 𝔽₂` project onto every coordinate) is exactly why `MP_6` fails.
* **A `max`-of-finitely-many-witnesses step.**  Each coordinate supplies its own stabilization
  index / nilpotency exponent / annihilator bound; `Finset.univ.sup` over a *finite* `ι` turns them
  into one uniform index.  This is the mathematical content of the whole `MP_5`/`MP_6` split for
  this file.
* **An ACC bootstrap** (`exists_stable_of_no_strict_ascent` and its dual).  `P_89`/`P_90` state
  their chain condition in the weak form *"some `n` has `f (n+1) ≤ f n`"* rather than *"the chain
  is eventually constant"*.  The weak form does **not** directly combine across coordinates (each
  coordinate's good index can be different, and a coordinate may resume growing afterwards), so it
  is first upgraded to eventual constancy by extracting a strictly increasing subsequence from a
  non-stabilizing chain.

The `MP_6` refutations all go through `not_MP_6_of_booleanWitness`
(`DartLean/Slop/Products/PiBooleanProducts.lean`) with the standing witness `∏_{n ∈ ℕ} 𝔽₂`; the
`BooleanWitness` facts they need (a strictly increasing chain of principal ideals, an infinite
independent family of coordinate ideals, an unbounded annihilator chain) live in
`DartLean/Slop/Framework/LocalMetaProperty.lean` and, where new, in the individual `Meta.lean` files.
-/

/-! ## An ACC/DCC bootstrap: the weak chain form upgrades to eventual constancy

`P_89`/`P_90` are stated as *"every ascending (descending) chain of annihilators has some `n` with
`f (n+1) ≤ f n`"*.  That form is equivalent to the usual chain condition, but the equivalence is
not definitional: the given `n` need not be a point past which the chain is constant.  The two
lemmas below make the upgrade, by feeding the hypothesis a strictly monotone *subsequence* of a
chain that never stabilizes. -/

/-- **Ascending form.**  If no `P`-chain ascends strictly at every step, then every `P`-chain is
eventually constant.

Contrapositive of the obvious direction: if `f` never stabilizes, recursively pick `h (k+1) > h k`
with `f (h (k+1)) ≠ f (h k)`; monotonicity turns `≠` into `<`, so `f ∘ h` is a `P`-chain that
ascends strictly at every step. -/
theorem exists_stable_of_no_strict_ascent {α : Type*} [PartialOrder α] {P : α → Prop}
    (hacc : ∀ g : ℕ → α, (∀ n, P (g n)) → (∀ n, g n ≤ g (n + 1)) → ∃ n, g (n + 1) ≤ g n)
    (f : ℕ → α) (hP : ∀ n, P (f n)) (hmono : ∀ n, f n ≤ f (n + 1)) :
    ∃ N, ∀ m, N ≤ m → f m = f N := by
  classical
  by_contra hcon
  push Not at hcon
  have hmono' : Monotone f := monotone_nat_of_le_succ hmono
  -- From every index, a strictly later index with a strictly larger value.
  have step : ∀ N : ℕ, ∃ m, N < m ∧ f N < f m := by
    intro N
    obtain ⟨m, hm, hne⟩ := hcon N
    refine ⟨m, ?_, lt_of_le_of_ne (hmono' hm) (Ne.symm hne)⟩
    rcases eq_or_lt_of_le hm with rfl | h
    · exact absurd rfl hne
    · exact h
  choose next hnext hlt using step
  let h : ℕ → ℕ := fun k => Nat.rec 0 (fun _ m => next m) k
  have hstep : ∀ k, f (h k) < f (h (k + 1)) := fun k => hlt (h k)
  obtain ⟨k, hk⟩ := hacc (fun k => f (h k)) (fun k => hP _) (fun k => (hstep k).le)
  exact absurd (le_antisymm (hstep k).le hk) (hstep k).ne

/-- **Descending form**, the exact dual of `exists_stable_of_no_strict_ascent` (used for `P_90`). -/
theorem exists_stable_of_no_strict_descent {α : Type*} [PartialOrder α] {P : α → Prop}
    (hdcc : ∀ g : ℕ → α, (∀ n, P (g n)) → (∀ n, g (n + 1) ≤ g n) → ∃ n, g n ≤ g (n + 1))
    (f : ℕ → α) (hP : ∀ n, P (f n)) (hanti : ∀ n, f (n + 1) ≤ f n) :
    ∃ N, ∀ m, N ≤ m → f m = f N :=
  exists_stable_of_no_strict_ascent (α := αᵒᵈ) (P := P)
    (fun g hg hmono => hdcc g hg hmono) f hP hanti

/-! ## Initial products of a sequence (for `P_82`, T-nilpotence)

`P_82`'s second conjunct asks for *some* `n` with `f 0 * ⋯ * f n = 0`.  Combining finitely many
coordinates needs one `n` that works for all of them at once, which is legitimate because a
vanishing initial product stays vanishing when the product is extended. -/

/-- If an initial product of a sequence vanishes, so does every longer initial product. -/
theorem prod_ofFn_eq_zero_of_le {A : Type*} [Ring A] (g : ℕ → A) {m : ℕ}
    (hm : (List.ofFn (fun k : Fin (m + 1) => g k)).prod = 0) :
    ∀ n, m ≤ n → (List.ofFn (fun k : Fin (n + 1) => g k)).prod = 0 := by
  intro n
  induction n with
  | zero =>
      intro h
      have hm0 : m = 0 := Nat.le_zero.mp h
      subst hm0; exact hm
  | succ n ih =>
      intro h
      rcases Nat.lt_or_ge m (n + 1) with hlt | hge
      · have hprev := ih (Nat.lt_succ_iff.mp hlt)
        rw [List.ofFn_succ', List.prod_concat]
        simp only [Fin.val_castSucc]
        rw [hprev, zero_mul]
      · have hmn : m = n + 1 := le_antisymm h hge
        subst hmn; exact hm


namespace PiIdeal

variable {ι : Type u} {R : ι → Type v} [∀ i, Ring (R i)]

/-! ## Coordinate projections of ideals of a product -/

/-- The `i`-th coordinate of a product ideal is the `i`-th factor (no finiteness needed). -/
theorem proj_pi (J : ∀ i, Ideal (R i)) (i : ι) : proj (Ideal.pi J) i = J i :=
  Ideal.map_evalRingHom_pi i

/-- `Ideal.pi ⊥ = ⊥`: an element vanishing in every coordinate is `0`. -/
theorem pi_bot : Ideal.pi (fun i => (⊥ : Ideal (R i))) = ⊥ := by
  refine le_antisymm (fun x hx => ?_) bot_le
  have h : ∀ i, x i = 0 := fun i => by
    simpa using (Ideal.mem_pi _ _).mp hx i
  have hx0 : x = 0 := by funext i; simpa using h i
  simp [hx0]

/-- **Projections preserve independence.**  If `f` is an independent family of ideals of
`∀ i, R i`, then for each fixed coordinate `i` the family of projections is independent in `R i`.

The point is the central idempotent `e = Pi.single i 1`: a common element `y` of `proj A i` and
`proj B i` is `a i` for some `a ∈ A` and `b i` for some `b ∈ B`, and then `e * a = e * b` lies in
`A ⊓ B = ⊥`, whence `y = 0`.  No finiteness of `ι` is used. -/
theorem iSupIndep_proj {κ : Type*} {f : κ → Ideal (∀ i, R i)} (h : iSupIndep f) (i : ι) :
    iSupIndep (fun k => proj (f k) i) := by
  classical
  intro k
  rw [disjoint_iff_inf_le]
  rintro y ⟨hy1, hy2⟩
  have hsup : (⨆ m, ⨆ _ : m ≠ k, proj (f m) i) = proj (⨆ m, ⨆ _ : m ≠ k, f m) i := by
    simp only [proj, Ideal.map_iSup]
  rw [hsup] at hy2
  obtain ⟨a, haA, ha⟩ := mem_proj_iff.mp hy1
  obtain ⟨b, hbB, hb⟩ := mem_proj_iff.mp hy2
  set e : ∀ j, R j := Pi.single i 1 with he
  have hea : e * a ∈ f k := (f k).mul_mem_left _ haA
  have heb : e * b ∈ (⨆ m, ⨆ _ : m ≠ k, f m) := Ideal.mul_mem_left _ _ hbB
  have heq : e * a = e * b := by
    funext j
    by_cases hj : j = i
    · subst hj; simp [he, ha, hb]
    · simp [he, Pi.single_eq_of_ne hj]
  have hmem : e * a ∈ (⊥ : Ideal (∀ j, R j)) := by
    refine disjoint_iff_inf_le.mp (h k) ⟨hea, ?_⟩
    rw [heq]; exact heb
  have h0 : e * a = 0 := by simpa using hmem
  have := congrFun h0 i
  simpa [he, ha] using this

/-! ## Principal ideals of a product -/

/-- A principal ideal of a product is the product of the coordinate principal ideals. -/
theorem span_singleton_eq_pi (a : ∀ i, R i) :
    Ideal.span {a} = Ideal.pi (fun i => Ideal.span {a i}) := by
  refine le_antisymm (Ideal.span_le.mpr ?_) (fun x hx => ?_)
  · rintro y rfl
    exact (Ideal.mem_pi _ _).mpr fun i => Ideal.mem_span_singleton_self _
  · have hx' : ∀ i, ∃ r : R i, r * a i = x i := fun i =>
      Ideal.mem_span_singleton'.mp ((Ideal.mem_pi _ _).mp hx i)
    choose r hr using hx'
    exact Ideal.mem_span_singleton'.mpr ⟨r, funext hr⟩

/-- The `i`-th coordinate of a principal ideal is principal, generated by the `i`-th coordinate of
the generator. -/
theorem proj_span_singleton (a : ∀ i, R i) (i : ι) :
    proj (Ideal.span {a}) i = Ideal.span {a i} := by
  rw [span_singleton_eq_pi, proj_pi]

theorem isPrincipal_proj {I : Ideal (∀ i, R i)} (h : Submodule.IsPrincipal I) (i : ι) :
    Submodule.IsPrincipal (proj I i) := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨a i, proj_span_singleton a i⟩

/-- **Conversely, for a finite index type**, an ideal all of whose coordinates are principal is
principal — its generator is the tuple of the coordinate generators. -/
theorem isPrincipal_of_forall_proj [Finite ι] {I : Ideal (∀ i, R i)}
    (h : ∀ i, Submodule.IsPrincipal (proj I i)) : Submodule.IsPrincipal I := by
  choose a ha using fun i => (h i).principal
  refine ⟨fun i => a i, ?_⟩
  change I = Ideal.span {(fun i => a i : ∀ i, R i)}
  have h1 : Ideal.span {(fun i => a i : ∀ i, R i)} = Ideal.pi (fun i => Ideal.span {a i}) :=
    span_singleton_eq_pi _
  have h2 : Ideal.pi (fun i => Ideal.span {a i}) = Ideal.pi (proj I) :=
    congrArg Ideal.pi (funext fun i => (ha i).symm)
  rw [h1, h2, pi_proj_eq]

/-! ## Annihilators in a product

Both `P_86` (annihilator ideals) and `P_89`/`P_90` (annihilator *sets*) need the same computation:
`a` kills `X` iff each coordinate `a i` kills the `i`-th coordinate projection of `X`.  This needs
no finiteness. -/

/-- The `i`-th coordinate projection of a subset of a product. -/
abbrev projSet (X : Set (∀ i, R i)) (i : ι) : Set (R i) := (fun x => x i) '' X

theorem mul_eq_zero_iff_forall (a x : ∀ i, R i) : a * x = 0 ↔ ∀ i, a i * x i = 0 := by
  constructor
  · intro h i; exact congrFun h i
  · intro h; funext i; exact h i

/-- **Left annihilators in a product are products of left annihilators.** -/
theorem leftAnnihilator_eq_pi (X : Set (∀ i, R i)) :
    leftAnnihilator X = Ideal.pi (fun i => leftAnnihilator (projSet X i)) := by
  ext a
  simp only [mem_leftAnnihilator, Ideal.mem_pi]
  constructor
  · rintro h i y ⟨x, hx, rfl⟩
    exact (mul_eq_zero_iff_forall a x).mp (h x hx) i
  · intro h x hx
    refine (mul_eq_zero_iff_forall a x).mpr fun i => ?_
    exact (mem_leftAnnihilator).mp (h i) (x i) ⟨x, hx, rfl⟩

theorem proj_leftAnnihilator (X : Set (∀ i, R i)) (i : ι) :
    proj (leftAnnihilator X) i = leftAnnihilator (projSet X i) := by
  rw [leftAnnihilator_eq_pi, proj_pi]

/-- The set-level version, matching the literal shape of `P_89`/`P_90`'s predicate. -/
theorem annSet_eq (X : Set (∀ i, R i)) :
    {a : (∀ i, R i) | ∀ x ∈ X, a * x = 0}
      = {a : (∀ i, R i) | ∀ i, a i ∈ {b : R i | ∀ y ∈ projSet X i, b * y = 0}} := by
  ext a
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro h i y ⟨x, hx, rfl⟩
    exact (mul_eq_zero_iff_forall a x).mp (h x hx) i
  · intro h x hx
    exact (mul_eq_zero_iff_forall a x).mpr fun i => h i (x i) ⟨x, hx, rfl⟩

/-! ## Powers of ideals in a product (for `P_20`, semiprimary) -/

theorem pi_mul_le (A B : ∀ i, Ideal (R i)) :
    Ideal.pi A * Ideal.pi B ≤ Ideal.pi (fun i => A i * B i) := by
  refine Submodule.mul_le.mpr fun x hx y hy => (Ideal.mem_pi _ _).mpr fun i => ?_
  exact Submodule.mul_mem_mul ((Ideal.mem_pi _ _).mp hx i) ((Ideal.mem_pi _ _).mp hy i)

/-- **A power of a product ideal lies in the product of the powers.**  This is the inequality that
turns "each `J i` is nilpotent with exponent `n i`" into "`Ideal.pi J` is nilpotent", once a
uniform exponent has been chosen (which needs `ι` finite). -/
theorem pi_pow_le (J : ∀ i, Ideal (R i)) (n : ℕ) :
    (Ideal.pi J) ^ n ≤ Ideal.pi (fun i => J i ^ n) := by
  induction n with
  | zero =>
      refine fun x _ => (Ideal.mem_pi _ _).mpr fun i => ?_
      simp only [Submodule.pow_zero, Ideal.one_eq_top]
      trivial
  | succ n ih =>
      calc (Ideal.pi J) ^ (n + 1)
          = (Ideal.pi J) ^ n * Ideal.pi J := by rw [Submodule.pow_succ]
        _ ≤ Ideal.pi (fun i => J i ^ n) * Ideal.pi J := mul_le_mul' ih le_rfl
        _ ≤ Ideal.pi (fun i => J i ^ n * J i) := pi_mul_le _ _
        _ = Ideal.pi (fun i => J i ^ (n + 1)) := by simp only [Submodule.pow_succ]

/-! ## The chain condition on a sublattice of `Ideal (∀ i, R i)`, for finite `ι`

`P_86` and `P_88` both state their chain condition as `WellFoundedGT` of a *subtype* of
`Ideal R` cut out by a predicate (principal ideals; annihilator ideals).  The lemma below handles
both at once: it is enough that the predicate is preserved by coordinate projection, since for a
finite index type an ideal is determined by its projections and the stabilization indices can be
maxed. -/

/-- **Chain conditions on projection-stable sublattices pass to finite products.**

`C i` cuts out a sublattice of `Ideal (R i)` and `D` one of `Ideal (∀ i, R i)`; the only
compatibility needed is that projecting a `D`-ideal lands in `C i`.  Given a monotone chain in the
`D`-sublattice, each coordinate chain stabilizes; `Finset.univ.sup` of the indices stabilizes all
of them at once, and `PiIdeal.pi_proj_eq` reassembles the equality. -/
theorem wellFoundedGT_of_proj [Finite ι] {C : ∀ i, Ideal (R i) → Prop}
    {D : Ideal (∀ i, R i) → Prop}
    (hproj : ∀ I : Ideal (∀ i, R i), D I → ∀ i, C i (proj I i))
    (hwf : ∀ i, WellFoundedGT {J : Ideal (R i) // C i J}) :
    WellFoundedGT {I : Ideal (∀ i, R i) // D I} := by
  classical
  cases nonempty_fintype ι
  rw [wellFoundedGT_iff_monotone_chain_condition]
  intro a
  have hb : ∀ i, ∃ n, ∀ m, n ≤ m → proj (a n).val i = proj (a m).val i := by
    intro i
    obtain ⟨n, hn⟩ := (wellFoundedGT_iff_monotone_chain_condition.mp (hwf i))
      ⟨fun n => ⟨proj (a n).val i, hproj _ (a n).property i⟩,
        fun p q hpq => Ideal.map_mono (a.monotone hpq)⟩
    exact ⟨n, fun m hm => congrArg Subtype.val (hn m hm)⟩
  choose nn hnn using hb
  refine ⟨Finset.univ.sup nn, fun m hm => Subtype.ext ?_⟩
  have key : ∀ i, proj (a (Finset.univ.sup nn)).val i = proj (a m).val i := by
    intro i
    have h1 : nn i ≤ Finset.univ.sup nn := Finset.le_sup (Finset.mem_univ i)
    rw [← hnn i _ h1, hnn i m (le_trans h1 hm)]
  rw [← pi_proj_eq (a (Finset.univ.sup nn)).val, ← pi_proj_eq (a m).val]
  exact congrArg Ideal.pi (funext key)


end PiIdeal

end DartLean
