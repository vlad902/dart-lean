module

public import DartLean.Slop.RingProperties.P_51.Def
public import DartLean.Slop.Products.PiUpperTriangular
public import DartLean.Slop.Framework.LocalizationMetaProperty
public import DartLean.Slop.Framework.FiniteTypeMetaProperty
public import DartLean.Slop.PI.PIMatrixRegev
public import DartLean.Slop.Framework.LocalMetaProperty

@[expose] public section

namespace DartLean

open P51

/-! # Metaproperties of `P_51` (polynomial identity / PI ring)

DART records `PROP_000051` as having the metaproperties: subrings (`MP_3`), quotients (`MP_4`),
finite products (`MP_5`), and center (`MP_10`, via the generic `MP_10_of_MP_3` bridge once `MP_3`
is proved).

`MP_3` and `MP_4` are both essentially free given `P_51`'s shape (`∃ n P, (nondegenerate) ∧
∀ r, evalPI r P = 0`, from `DartLean/Slop/RingProperties/P_51/Def.lean`): the *same* witness
polynomial `P` works for a subring (`evalPI_map` along the inclusion, using its injectivity to pull
`0` back) or a quotient (`evalPI_map` along the quotient map, using its surjectivity to lift the
tuple `r` back to `R`, since `evalPI (mk' ∘ r') P = mk' (evalPI r' P) = mk' 0 = 0`).

`MP_5` (finite products) genuinely needs a *different* witness polynomial, combining the finitely
many per-factor identities into one for the whole product.  This is the "disjoint blocks of
variables" construction of `MP_5_P_51`, supported by the `P51.LettersIn`/`P51.SuppIn` API
developed just below. -/

namespace P51

/-! ### Combining polynomial identities over disjoint blocks of variables

The construction behind `MP_5_P_51`: given one identity per factor of a finite product, give
each factor its own *disjoint block* of variable indices inside a single `Fin N`, push the
per-factor identities into `FreeIntAlgebra N` along those blocks, and multiply them together in
a fixed order.  The resulting polynomial vanishes on the product (each coordinate kills its own
factor), and its coefficient at the concatenation of the per-block witness words is `1` because
words over disjoint alphabets factor uniquely. -/

section Blocks

variable {m n : ℕ}

/-- Every letter of the word `x` lies in `s`. -/
def LettersIn (s : Set (Fin n)) (x : FreeMonoid (Fin n)) : Prop :=
  ∀ a ∈ FreeMonoid.toList x, a ∈ s

/-- Every word in the support of `P` has all of its letters in `s`. -/
def SuppIn (s : Set (Fin n)) (P : FreeIntAlgebra n) : Prop :=
  ∀ x, P.coeff x ≠ 0 → LettersIn s x

theorem lettersIn_one (s : Set (Fin n)) : LettersIn s 1 := by
  intro a ha
  rw [FreeMonoid.toList_one] at ha
  exact absurd ha (List.not_mem_nil)

theorem lettersIn_mul {s : Set (Fin n)} {x y : FreeMonoid (Fin n)}
    (hx : LettersIn s x) (hy : LettersIn s y) : LettersIn s (x * y) := by
  intro a ha
  rw [FreeMonoid.toList_mul, List.mem_append] at ha
  exact ha.elim (hx a) (hy a)

theorem LettersIn.mono {s t : Set (Fin n)} {x : FreeMonoid (Fin n)} (hx : LettersIn s x)
    (hst : s ⊆ t) : LettersIn t x := fun a ha => hst (hx a ha)

theorem SuppIn.mono {s t : Set (Fin n)} {P : FreeIntAlgebra n} (hP : SuppIn s P) (hst : s ⊆ t) :
    SuppIn t P := fun x hx => (hP x hx).mono hst

theorem lettersIn_map (f : Fin m → Fin n) (x : FreeMonoid (Fin m)) :
    LettersIn (Set.range f) (FreeMonoid.map f x) := by
  intro a ha
  rw [FreeMonoid.toList_map, List.mem_map] at ha
  obtain ⟨b, -, rfl⟩ := ha
  exact ⟨b, rfl⟩

theorem lettersIn_listProd {ι : Type*} {s : Set (Fin n)} (v : ι → FreeMonoid (Fin n))
    (L : List ι) (h : ∀ i ∈ L, LettersIn s (v i)) : LettersIn s ((L.map v).prod) := by
  induction L with
  | nil => simpa using lettersIn_one s
  | cons i t ih =>
    rw [List.map_cons, List.prod_cons]
    exact lettersIn_mul (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

theorem suppIn_one (s : Set (Fin n)) : SuppIn s (1 : FreeIntAlgebra n) := by
  intro x hx
  have hx' : x ∈ (1 : FreeIntAlgebra n).coeff.support := Finsupp.mem_support_iff.mpr hx
  have hx1 : x = 1 := Finset.mem_one.mp (MonoidAlgebra.support_coeff_one_subset hx')
  subst hx1
  exact lettersIn_one s

theorem suppIn_mul {s : Set (Fin n)} {P Q : FreeIntAlgebra n}
    (hP : SuppIn s P) (hQ : SuppIn s Q) : SuppIn s (P * Q) := by
  classical
  intro x hx
  have hx' : x ∈ (P * Q).coeff.support := Finsupp.mem_support_iff.mpr hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp (MonoidAlgebra.support_coeff_mul_subset P Q hx')
  exact lettersIn_mul (hP a (Finsupp.mem_support_iff.mp ha))
    (hQ b (Finsupp.mem_support_iff.mp hb))

theorem suppIn_listProd {ι : Type*} {s : Set (Fin n)} (Q : ι → FreeIntAlgebra n) (L : List ι)
    (h : ∀ i ∈ L, SuppIn s (Q i)) : SuppIn s ((L.map Q).prod) := by
  induction L with
  | nil => simpa using suppIn_one s
  | cons i t ih =>
    rw [List.map_cons, List.prod_cons]
    exact suppIn_mul (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

/-- Pushing a polynomial forward along a relabeling `f` of the variables lands in the
sub-`ℤ`-module of polynomials whose words only use letters in the range of `f`. -/
theorem suppIn_mapDomain (f : Fin m → Fin n) (P : FreeIntAlgebra m) :
    SuppIn (Set.range f) (MonoidAlgebra.mapDomainRingHom ℤ (FreeMonoid.map f) P) := by
  classical
  intro x hx
  have hx' : x ∈ (Finsupp.mapDomain (FreeMonoid.map f) P.coeff).support :=
    Finsupp.mem_support_iff.mpr hx
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hx')
  exact lettersIn_map f v

/-- Relabeling along an injective `f` preserves coefficients. -/
theorem coeff_mapDomain_map (f : Fin m → Fin n) (hf : Function.Injective f)
    (P : FreeIntAlgebra m) (v : FreeMonoid (Fin m)) :
    (MonoidAlgebra.mapDomainRingHom ℤ (FreeMonoid.map f) P).coeff (FreeMonoid.map f v)
      = P.coeff v :=
  Finsupp.mapDomain_apply_of_injective (fun _ _ h => FreeMonoid.ext
    (List.map_injective_iff.mpr hf (congrArg FreeMonoid.toList h))) _ _

/-- **Naturality of `evalPI` in the variables.** Evaluating a relabeled polynomial is the same
as evaluating the original polynomial at the relabeled tuple. -/
theorem evalPI_mapDomain {R : Type*} [Ring R] (f : Fin m → Fin n) (r : Fin n → R)
    (P : FreeIntAlgebra m) :
    evalPI r (MonoidAlgebra.mapDomainRingHom ℤ (FreeMonoid.map f) P)
      = evalPI (fun i => r (f i)) P := by
  have hlift : ∀ v : FreeMonoid (Fin m),
      FreeMonoid.lift r (FreeMonoid.map f v) = FreeMonoid.lift (fun i => r (f i)) v := by
    have : (FreeMonoid.lift r).comp (FreeMonoid.map f) = FreeMonoid.lift (fun i => r (f i)) :=
      FreeMonoid.hom_eq fun _ => by simp
    exact fun v => congrArg (fun g => (g : FreeMonoid (Fin m) →* R) v) this
  rw [evalPI_apply, evalPI_apply]
  change (Finsupp.mapDomain (FreeMonoid.map f) P.coeff).sum _ = _
  rw [Finsupp.sum_mapDomain_index (by simp) (by intro _ _ _; rw [add_zsmul])]
  exact Finsupp.sum_congr fun v _ => by rw [hlift]

/-- A list with all entries in `s` and a list with all entries in `t`, for `s` and `t` disjoint,
concatenate uniquely: there is no way to move letters across the seam. -/
theorem append_inj_of_disjoint_alphabets {α : Type*} {s t : Set α} (hst : Disjoint s t)
    {a₁ a₂ b₁ b₂ : List α} (ha₁ : ∀ x ∈ a₁, x ∈ s) (ha₂ : ∀ x ∈ a₂, x ∈ s)
    (hb₁ : ∀ x ∈ b₁, x ∈ t) (hb₂ : ∀ x ∈ b₂, x ∈ t)
    (h : a₁ ++ b₁ = a₂ ++ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have key : ∀ c : List α, (∀ x ∈ c, x ∈ s) → (∀ x ∈ c, x ∈ t) → c = [] := by
    intro c hcs hct
    cases c with
    | nil => rfl
    | cons a l => exact absurd (hct a (by simp)) (Set.disjoint_left.mp hst (hcs a (by simp)))
  rcases List.append_eq_append_iff.mp h with ⟨c, hc₁, hc₂⟩ | ⟨c, hc₁, hc₂⟩
  · have hcnil : c = [] :=
      key c (fun x hx => ha₂ x (by rw [hc₁]; simp [hx])) (fun x hx => hb₁ x (by rw [hc₂]; simp [hx]))
    subst hcnil
    simp only [List.append_nil, List.nil_append] at hc₁ hc₂
    exact ⟨hc₁.symm, hc₂⟩
  · have hcnil : c = [] :=
      key c (fun x hx => ha₁ x (by rw [hc₁]; simp [hx])) (fun x hx => hb₂ x (by rw [hc₂]; simp [hx]))
    subst hcnil
    simp only [List.append_nil, List.nil_append] at hc₁ hc₂
    exact ⟨hc₁, hc₂.symm⟩

/-- The `FreeMonoid` form of `append_inj_of_disjoint_alphabets`. -/
theorem mul_inj_of_disjoint {s t : Set (Fin n)} (hst : Disjoint s t)
    {a₁ a₂ b₁ b₂ : FreeMonoid (Fin n)} (ha₁ : LettersIn s a₁) (ha₂ : LettersIn s a₂)
    (hb₁ : LettersIn t b₁) (hb₂ : LettersIn t b₂) (h : a₁ * b₁ = a₂ * b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have h' : FreeMonoid.toList a₁ ++ FreeMonoid.toList b₁
      = FreeMonoid.toList a₂ ++ FreeMonoid.toList b₂ := by
    rw [← FreeMonoid.toList_mul, ← FreeMonoid.toList_mul, h]
  obtain ⟨h₁, h₂⟩ := append_inj_of_disjoint_alphabets hst ha₁ ha₂ hb₁ hb₂ h'
  exact ⟨FreeMonoid.ext h₁, FreeMonoid.ext h₂⟩

/-- **Nondegeneracy of the combined polynomial.** If each `Q i` is supported on words over its
own alphabet `A i`, the alphabets are pairwise disjoint along `L`, and `Q i` has coefficient `1`
at a word `v i` over `A i`, then the ordered product of the `Q i` has coefficient `1` at the
concatenation of the `v i`. -/
theorem coeff_listProd_eq_one {ι : Type*} (A : ι → Set (Fin n)) (Q : ι → FreeIntAlgebra n)
    (v : ι → FreeMonoid (Fin n)) (hQ : ∀ i, SuppIn (A i) (Q i))
    (hv : ∀ i, LettersIn (A i) (v i)) (hc : ∀ i, (Q i).coeff (v i) = 1) :
    ∀ L : List ι, L.Pairwise (fun i j => Disjoint (A i) (A j)) →
      ((L.map Q).prod).coeff ((L.map v).prod) = 1 := by
  classical
  intro L
  induction L with
  | nil => intro _; simp [MonoidAlgebra.one_def]
  | cons i t ih =>
    intro hpair
    rw [List.pairwise_cons] at hpair
    obtain ⟨hdis, hpt⟩ := hpair
    have ihv := ih hpt
    set B : Set (Fin n) := {x | ∃ j ∈ t, x ∈ A j} with hB
    have hRest : SuppIn B ((t.map Q).prod) :=
      suppIn_listProd Q t fun j hj => (hQ j).mono fun x hx => ⟨j, hj, hx⟩
    have hWRest : LettersIn B ((t.map v).prod) :=
      lettersIn_listProd v t fun j hj => (hv j).mono fun x hx => ⟨j, hj, hx⟩
    have hdisB : Disjoint (A i) B := by
      rw [Set.disjoint_left]
      rintro x hxi ⟨j, hj, hxj⟩
      exact Set.disjoint_left.mp (hdis j hj) hxi hxj
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, MonoidAlgebra.coeff_mul]
    rw [Finsupp.sum_eq_single (v i) ?_ ?_]
    · rw [hc i, Finsupp.sum_eq_single ((t.map v).prod) ?_ ?_]
      · rw [ihv, ite_eq_left rfl, one_mul]
      · intro b hb hbne
        refine ite_eq_right fun heq => hbne ?_
        exact (mul_inj_of_disjoint hdisB (hv i) (hv i) (hRest b hb) hWRest heq).2
      · intro _; simp
    · intro b hb hbne
      refine Finset.sum_eq_zero fun c hc' => ?_
      refine ite_eq_right fun heq => hbne ?_
      exact (mul_inj_of_disjoint hdisB (hQ i b hb) (hv i)
        (hRest c (Finsupp.mem_support_iff.mp hc')) hWRest heq).1
    · intro _; simp

/-! #### Maximal word length of the combined polynomial

`P_51` asks for its coefficient-`1` word to have **maximal length** in the support ("monic",
McConnell–Robson 13.1.2).  For the block construction this is pure bookkeeping: a word in the
support of a product of polynomials is a concatenation of words from the supports of the factors
(`MonoidAlgebra.support_coeff_mul_subset`), and length is additive along concatenation, so the
per-factor bounds add up to a bound for the product — which is exactly the length of the
concatenated witness word. -/

/-- Length is additive along an ordered product of words. -/
theorem length_listProd {ι : Type*} (v : ι → FreeMonoid (Fin n)) (L : List ι) :
    ((L.map v).prod).toList.length = (L.map fun i => (v i).toList.length).sum := by
  induction L with
  | nil => simp [FreeMonoid.toList_one]
  | cons i t ih => simp only [List.map_cons, List.prod_cons, List.sum_cons, FreeMonoid.toList_mul, List.length_append, ih]

/-- **Per-factor length bound transports along a relabeling.** Pushing `P` forward along `f`
sends its support to the `f`-relabelings of `P`'s support, and relabeling preserves length. -/
theorem length_le_of_mem_support_mapDomain (f : Fin m → Fin n) (P : FreeIntAlgebra m)
    {u : FreeMonoid (Fin m)} (h : ∀ x ∈ P.coeff.support, x.toList.length ≤ u.toList.length) :
    ∀ x ∈ (MonoidAlgebra.mapDomainRingHom ℤ (FreeMonoid.map f) P).coeff.support,
      x.toList.length ≤ (FreeMonoid.map f u).toList.length := by
  classical
  intro x hx
  have hx' : x ∈ (Finsupp.mapDomain (FreeMonoid.map f) P.coeff).support :=
    Finsupp.mem_support_iff.mpr (Finsupp.mem_support_iff.mp hx)
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hx')
  rw [P51.length_map, P51.length_map]
  exact h y hy

/-- **Maximal length of the combined polynomial.** If every word in the support of `Q i` is at
most as long as the block witness word `v i`, then every word in the support of the ordered
product `∏ᵢ Q i` is at most as long as the concatenation `∏ᵢ v i`. -/
theorem length_le_of_mem_support_listProd {ι : Type*} (Q : ι → FreeIntAlgebra n)
    (v : ι → FreeMonoid (Fin n)) (L : List ι)
    (h : ∀ i ∈ L, ∀ x ∈ (Q i).coeff.support, x.toList.length ≤ (v i).toList.length) :
    ∀ x ∈ ((L.map Q).prod).coeff.support, x.toList.length ≤ ((L.map v).prod).toList.length := by
  classical
  induction L with
  | nil =>
    intro x hx
    simp only [List.map_nil, List.prod_nil] at hx ⊢
    have hx1 : x = 1 := Finset.mem_one.mp (MonoidAlgebra.support_coeff_one_subset hx)
    subst hx1
    simp [FreeMonoid.toList_one]
  | cons i t ih =>
    intro x hx
    rw [List.map_cons, List.prod_cons] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ :=
      Finset.mem_mul.mp (MonoidAlgebra.support_coeff_mul_subset _ _ hx)
    rw [List.map_cons, List.prod_cons, FreeMonoid.toList_mul, FreeMonoid.toList_mul, List.length_append, List.length_append]
    exact Nat.add_le_add (h i (by simp) a ha) (ih (fun j hj => h j (by simp [hj])) b hb)

end Blocks

end P51

/-- **Subrings.** The same witness polynomial `P` for `R` is a witness for any subring `S`: for
`r : Fin n → S`, `S.subtype (evalPI r P) = evalPI (S.subtype ∘ r) P = 0` in `R` (the middle
equality is `evalPI_map`, the last is `P`'s identity property for `R` applied to the tuple
`S.subtype ∘ r` of elements of `R`), and `S.subtype` is injective, so `evalPI r P = 0` in `S`
already. -/
@[dart_metaproperty]
theorem MP_3_P_51 : MP_3 P_51 := by
  dsimp [MP_3, P_51]
  intro R _ S h
  obtain ⟨n, P, hc, hid⟩ := h
  refine ⟨n, P, hc, fun r => ?_⟩
  apply S.subtype_injective
  rw [evalPI_map, map_zero]
  exact hid _

/-- **Quotients.** The same witness polynomial `P` for `R` is a witness for `R ⧸ I`: given
`r : Fin n → I.ringCon.Quotient`, lift each `r i` along the surjective quotient map `mk'` to some
`r' i : R` (`choose`), then `mk' (evalPI r' P) = evalPI (mk' ∘ r') P = evalPI r P` (the first
equality `evalPI_map`, second by the choice of lifts) equals `mk' 0 = 0` since `evalPI r' P = 0` by
`P`'s identity property for `R`. -/
@[dart_metaproperty]
theorem MP_4_P_51 : MP_4 P_51 := by
  dsimp [MP_4, P_51]
  intro R _ I hI h
  obtain ⟨n, P, hc, hid⟩ := h
  refine ⟨n, P, hc, fun r => ?_⟩
  choose r' hr' using fun i => I.ringCon.mk'_surjective (r i)
  have key := evalPI_map I.ringCon.mk' r' P
  simp only [hr'] at key
  rw [hid r', map_zero] at key
  exact key.symm

/-- **The center.** A free specialization of `MP_3_P_51` via the generic `MP_10_of_MP_3` bridge. -/
@[dart_metaproperty]
theorem MP_10_P_51 : MP_10 P_51 := MP_10_of_MP_3 MP_3_P_51

/-- **Finite products.** Standard PI theory (see e.g. Rowen, *Polynomial Identities in Ring
Theory*): give each factor `R i` its own block `Set.range (emb i)` of variable indices inside a
single `Fin N`, push its witness identity `P i` into `FreeIntAlgebra N` along that block, and
multiply the results together in a fixed order.  Evaluating at the `k`-th coordinate kills the
`k`-th factor of the product, so the whole ordered product vanishes; and the coefficient at the
concatenation of the pushed-forward witness words is `1` because the blocks are disjoint
(`coeff_listProd_eq_one`). -/
@[dart_metaproperty]
theorem MP_5_P_51 : MP_5 P_51 := by
  classical
  dsimp [MP_5, P_51]
  intro ι _ _ R _ hi
  simp only [RingProperty.left] at hi ⊢
  choose n P hnd hid using hi
  choose w hw using hnd
  have : Fintype ι := Fintype.ofFinite ι
  set N := Fintype.card ((i : ι) × Fin (n i)) with hN
  set e : ((i : ι) × Fin (n i)) ≃ Fin N := Fintype.equivFin _ with he
  set emb : (i : ι) → Fin (n i) → Fin N := fun i a => e ⟨i, a⟩ with hemb
  have hembinj : ∀ i, Function.Injective (emb i) := by
    intro i a b hab
    simpa using e.injective hab
  have hembdisj : ∀ i j : ι, i ≠ j → Disjoint (Set.range (emb i)) (Set.range (emb j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro x ⟨a, rfl⟩ ⟨b, hb⟩
    exact hij (congrArg Sigma.fst (e.injective hb)).symm
  set Q : ι → FreeIntAlgebra N := fun i =>
    MonoidAlgebra.mapDomainRingHom ℤ (FreeMonoid.map (emb i)) (P i) with hQdef
  set v : ι → FreeMonoid (Fin N) := fun i => FreeMonoid.map (emb i) (w i) with hvdef
  set L : List ι := Finset.univ.toList with hLdef
  have hmemL : ∀ i : ι, i ∈ L := fun i => Finset.mem_toList.mpr (Finset.mem_univ i)
  refine ⟨N, (L.map Q).prod, ⟨(L.map v).prod, ?_, ?_⟩, ?_⟩
  · refine coeff_listProd_eq_one (fun i => Set.range (emb i)) Q v
      (fun i => suppIn_mapDomain _ _) (fun i => lettersIn_map _ _)
      (fun i => by rw [hQdef, hvdef, coeff_mapDomain_map _ (hembinj i), (hw i).1]) L ?_
    exact (Finset.nodup_toList _).imp (fun {i j} hij => hembdisj i j hij)
  · -- Monicity: each block polynomial `Q i` inherits the maximal-length bound of `P i` along the
    -- relabeling `emb i`, and the bounds add up along the ordered product.
    exact length_le_of_mem_support_listProd Q v L fun i _ =>
      length_le_of_mem_support_mapDomain (emb i) (P i) (hw i).2
  · intro r
    funext k
    have hzero : evalPI (fun i => (Pi.evalRingHom R k) (r i)) ((L.map Q).prod) = 0 := by
      rw [map_list_prod]
      refine List.prod_eq_zero ?_
      rw [List.mem_map]
      refine ⟨Q k, List.mem_map_of_mem (hmemL k), ?_⟩
      rw [hQdef, evalPI_mapDomain]
      exact hid k _
    have hval := evalPI_map (Pi.evalRingHom R k) r ((L.map Q).prod)
    rw [hzero] at hval
    exact hval

/-! ### Corners (`MP_7`, `MP_8`)

DART-unrecorded (`METAPROP_000007` and `METAPROP_000008` both have no record for `PROP_000051`).  **`MP_7 P_51` holds, with no fullness**, so `MP_8` is free.

This is the corner analogue of `MP_3_P_51` (subrings): a polynomial identity is inherited by any
subset closed under addition and multiplication, and a corner `eRe` is exactly that.  The one
place a corner is *not* a subring — its identity is `e`, not `1` — would matter only for the
**constant term** of the identity, and the Peirce sandwich handles it on the nose:

```
(evalPI r P : eRe).val = e * evalPI (val ∘ r) P * e            (`P51.evalPI_val`)
```

holds for **every** word, the empty one included (`e * 1 * e = e = (1 : eRe).val`), because every
nonempty product of elements of `eRe` already absorbs `e` on both sides.  So the identity
transports without any hypothesis on `P`'s constant term and without a case split on whether `R`
is trivial.

Classical: Rowen, *Polynomial Identities in Ring Theory*, Academic Press 1980, §1.1 (PI-ness
passes to subrings — and `Mₙ(R)` is PI when `R` is, by Regev's theorem, so the *full* Morita
invariance `MP_1` also holds: `MP_2_P_51`/`MP_1_P_51` below). -/

section Corner

variable {R : Type u} [Ring R] {e : R} (he : IsIdempotentElem e)

/-- A product of elements of the corner `eRe`, read inside `R`, is its own Peirce truncation —
including the empty product, where both sides are `e`. -/
theorem P51.prod_val (l : List he.Corner) :
    (l.prod).val = e * (l.map (fun q : he.Corner => q.val)).prod * e := by
  induction l with
  | nil =>
      change e = e * 1 * e
      rw [mul_one, he.eq]
  | cons a t ih =>
      rw [List.prod_cons, List.map_cons, List.prod_cons]
      change a.val * (t.prod).val
        = e * (a.val * (t.map (fun q : he.Corner => q.val)).prod) * e
      rw [ih, ← mul_assoc e a.val, Corner.mul_val he a]
      simp only [mul_assoc]
      rw [← mul_assoc a.val e, Corner.val_mul he a]

/-- **The Peirce sandwich formula for evaluation.**  Evaluating a noncommutative integer
polynomial at a tuple from the corner `eRe` and reading the answer inside `R` is the same as
evaluating in `R` and truncating: `(P(r))ᵉᴿᵉ = e · P(r) · e`.  The empty word is the only
delicate case and it works because `e * 1 * e = e = (1 : eRe).val`. -/
theorem P51.evalPI_val {n : ℕ} (r : Fin n → he.Corner) (P : FreeIntAlgebra n) :
    (evalPI r P).val = e * evalPI (fun i => (r i).val) P * e := by
  have hlift : ∀ w : FreeMonoid (Fin n), (FreeMonoid.lift r w).val
      = e * FreeMonoid.lift (fun i => (r i).val) w * e := by
    intro w
    rw [FreeMonoid.lift_apply, FreeMonoid.lift_apply, P51.prod_val he, List.map_map]
    rfl
  rw [evalPI_apply, evalPI_apply]
  have h1 : Corner.valAddHom he (P.coeff.sum fun w c => c • FreeMonoid.lift r w)
      = P.coeff.sum fun w c => Corner.valAddHom he (c • FreeMonoid.lift r w) :=
    map_finsuppSum _ _ _
  have h2 : ((AddMonoidHom.mulRight e).comp (AddMonoidHom.mulLeft e))
        (P.coeff.sum fun w c => c • FreeMonoid.lift (fun i => (r i).val) w)
      = P.coeff.sum fun w c => ((AddMonoidHom.mulRight e).comp (AddMonoidHom.mulLeft e))
        (c • FreeMonoid.lift (fun i => (r i).val) w) :=
    map_finsuppSum _ _ _
  change Corner.valAddHom he (P.coeff.sum fun w c => c • FreeMonoid.lift r w)
    = ((AddMonoidHom.mulRight e).comp (AddMonoidHom.mulLeft e))
        (P.coeff.sum fun w c => c • FreeMonoid.lift (fun i => (r i).val) w)
  rw [h1, h2]
  refine Finsupp.sum_congr fun w _ => ?_
  rw [map_zsmul, map_zsmul]
  exact congrArg _ (hlift w)

end Corner

/-- **Every corner of a PI ring is a PI ring** — the *same* witness polynomial works.  No
fullness, so this is `MP_7`, not merely `MP_8`. -/
@[dart_metaproperty]
theorem MP_7_P_51 : MP_7 P_51 := by
  dsimp [MP_7, P_51, RingProperty.left]
  intro R _ e he h
  obtain ⟨n, P, hc, hid⟩ := h
  refine ⟨n, P, hc, fun r => Subtype.ext ?_⟩
  change (evalPI r P).val = 0
  rw [P51.evalPI_val he r P, hid, mul_zero, zero_mul]

/-- **The full-idempotent corner**, a free specialization of `MP_7_P_51`. -/
@[dart_metaproperty]
theorem MP_8_P_51 : MP_8 P_51 := MP_8_of_MP_7 MP_7_P_51

/-! ### Localizations (`MP_9`) -/

open MonoidAlgebra in
/-- **Every commutative ring is a PI ring**, satisfying the identity `x₀x₁ - x₁x₀`.  The
monic-witness clause (which is what rules out the zero identity) is witnessed by the word `x₀x₁`:
its coefficient is `1` by `P51.words_ne`, and it has maximal length by `P51.commutator_monic`. -/
theorem P_51_of_isMulCommutative (R : Type*) [Ring R] (hc : IsMulCommutative R) :
    P_51 R := by
  let _ : CommRing R := IsMulCommutative.instCommRing
  refine ⟨2, single (FreeMonoid.of 0 * FreeMonoid.of 1) (1 : ℤ)
      - single (FreeMonoid.of 1 * FreeMonoid.of 0) (1 : ℤ),
    ⟨FreeMonoid.of 0 * FreeMonoid.of 1, by
      simp [MonoidAlgebra.coeff_single, P51.words_ne], P51.commutator_monic⟩, fun r ↦ ?_⟩
  have hval : evalPI r (single (FreeMonoid.of 0 * FreeMonoid.of 1) (1 : ℤ)
      - single (FreeMonoid.of 1 * FreeMonoid.of 0) (1 : ℤ))
      = r 0 * r 1 - r 1 * r 0 := by
    simp [evalPI, MonoidAlgebra.lift_single, FreeMonoid.lift_apply]
  rw [hval, mul_comm (r 0) (r 1), sub_self]

/-- **`MP_9` for `PROP_000051` (PI ring)** — DART-unrecorded (`METAPROP_000009` has no record for
`PROP_000051`).

Degenerate but real, and the extreme case of the *commutative shadow* test: `MP_9` only ever
evaluates a property on **commutative** rings, and every commutative ring satisfies the identity
`x₀x₁ - x₁x₀`, so the hypothesis on `R` is not used at all.  (Contrast `MP_7_P_51`/`MP_8_P_51` in
this same file, which are genuine: a corner of a noncommutative PI ring is PI by a real argument.)
Rowen, *Polynomial Identities in Ring Theory*, §1.1. -/
@[dart_metaproperty]
theorem MP_9_P_51 : MP_9 P_51 :=
  MP_9_of_forall_isMulCommutative P_51 P_51_of_isMulCommutative

/-! ### `MP_11`, `MP_13`, `MP_15` — all three free from commutativity

`MP_11` (descent from the stalks), `MP_13` (`I`-adic completions) and `MP_15` (finitely generated
algebras) each conclude the property for a **commutative** ring, so a property enjoyed by *every*
commutative ring gets all three for free, with the hypothesis entirely unused.  Since
satisfying a polynomial identity holds for every commutative ring (P_51_of_isMulCommutative), this closes
the three DART-unrecorded pairs at once. -/

/-- **Descent from the localizations at primes.**  DART-unrecorded (`METAPROP_000011` has no record
for `PROP_000051`).  Degenerate, exactly as `MP_9_P_51`/`MP_10_P_51`:
`MP_11`'s conclusion is about a `CommRing`, and every commutative ring has the property.
See `DartLean.MP_11_of_forall_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_11_P_51 : MP_11 P_51 :=
  MP_11_of_forall_isMulCommutative P_51 P_51_of_isMulCommutative

/-- **`I`-adic completions.**  DART-unrecorded (`METAPROP_000013` has no record for
`PROP_000051`).  A polynomial identity of `R` holds in every quotient
`R ⧸ (Iᵏ • ⊤)`, and the completion is computed levelwise in these quotients (`evalPI_map`), so the
identity holds in `R̂`. -/
@[dart_metaproperty]
theorem MP_13_P_51 : MP_13 P_51 := by
  intro R _ I _ _ h
  obtain ⟨n, P, hc, hid⟩ := h
  refine ⟨n, P, hc, fun r => NCAdicCompletion.ext fun k => ?_⟩
  -- the identity holds in every quotient `R ⧸ (Iᵏ • ⊤)`, hence levelwise in the completion
  have hq : ∀ s : Fin n → R ⧸ (I ^ k • ⊤ : Ideal R), evalPI s P = 0 := fun s => by
    choose r' hr' using fun i => Ideal.Quotient.mk_surjective (s i)
    have key := evalPI_map (Ideal.Quotient.mk (I ^ k • ⊤ : Ideal R)) r' P
    simp only [hr'] at key
    rw [hid r', map_zero] at key
    exact key.symm
  change NCAdicCompletion.evalRingHom I k (evalPI r P) = 0
  rw [evalPI_map, hq]

/-- **Finitely generated algebras.**  DART-unrecorded (`METAPROP_000015` has no record for
`PROP_000051`).  `MP_15` is `commutative_only` and its conclusion is
about a `CommRing A`, so the hypothesis on `R` is unused.
See `DartLean.MP_15_of_forall_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_15_P_51 : MP_15 P_51 :=
  MP_15_of_forall_isMulCommutative P_51 P_51_of_isMulCommutative

/-! ### `R[X]` and `R⟦X⟧` (`MP_12`/`MP_14`) — both TRUE

The classical route (McConnell–Robson 13.1.9 +
13.1.10/13.1.11) is: **multilinearize** the monic identity, then observe that a multilinear identity
passes to any *central* extension.  Both halves live in `DartLean/Slop/PI/PIMultilinearization.lean`:

* `P51.exists_multilinear` — a ring satisfying a monic identity satisfies a multilinear one.  The
  formalization uses a *one-shot* version of the classical variable-by-variable linearization:
  with `w₀` the distinguished coefficient-`1` word of maximal length `d` and `ψ₀ : Fin d → Fin n`
  the function reading off its letters, the single substitution `xᵢ ↦ ∑_{ψ₀ k = i} y_k` has the
  exact coefficient formula `(evalPI (substOf ψ₀) P).coeff v = P.coeff (FreeMonoid.map ψ₀ v)`
  (`P51.coeff_evalPI_map`), so lengths are unchanged and every surviving word still has length
  `≤ d`.  Blending in all `d` new variables (`P51.blendList`) discards every word missing a
  variable; a word containing all `d` letters and of length `≤ d` is a permutation of `y₁⋯y_d`.
  The word `y₁⋯y_d` maps back to `w₀`, so it retains coefficient `1`.  Blending is itself an
  instance of the *same* substitution machinery, with the partial relabeling `xⱼ ↦ 0`
  (`P51.dropAt`) — that is why `P51.substOf` is indexed by `Fin m → Option (Fin n)`.
* `P51.evalPI_powerSeries_eq_zero` — a multilinear identity `f` of `R` is an identity of `R⟦X⟧`.
  The `X`-degree-`N` coefficient of `f (p₁,…,p_d)` is `∑_κ f (r_{1,κ 1}, …, r_{d,κ d})` summed over
  `κ ∈ Finset.piAntidiag univ N`: in a multilinear word each variable occurs exactly once, so the
  `X`-exponents can be reindexed from *positions in the word* to *variables*, uniformly across all
  words of `f` (`P51.coeff_listProd_powerSeries`).  Each summand is `0` because `f` is an identity
  of `R`.  The resulting identity is again multilinear, hence monic.

`MP_12` then comes for free from `MP_14`: `R[X] ↪ R⟦X⟧` is an injective ring hom, and a subring of a
ring satisfying an identity satisfies the same identity.  Note that `not_MP_6_P_51` (arbitrary
products) is no obstruction: that refutation needs a family of *unbounded* PI degree, whereas here
every "factor" satisfies the one fixed multilinear `f`. -/

/-- **Polynomial rings.**  DART-unrecorded (`METAPROP_000012` has no record for `PROP_000051`) —
proved via multilinearization, see the note above and
`DartLean/Slop/PI/PIMultilinearization.lean`. -/
@[dart_metaproperty]
theorem MP_12_P_51 : MP_12 P_51 := fun {_} _ h => P51.P_51_polynomial h

/-- **Formal power series.**  DART-unrecorded (`METAPROP_000014` has no record for `PROP_000051`) —
proved via multilinearization, see the note above and
`DartLean/Slop/PI/PIMultilinearization.lean`. -/
@[dart_metaproperty]
theorem MP_14_P_51 : MP_14 P_51 := fun {_} _ h => P51.P_51_powerSeries h

/-! ### Arbitrary products (`MP_6`) — **REFUTED**

DART-unrecorded (`METAPROP_000006` has no record for `PROP_000051`).

`MP_5_P_51` above combines *finitely many* per-factor identities into one by giving each factor its
own block of variables.  For an infinite family that construction has nothing to converge to, and
in fact no identity can survive: the classical obstruction is that PI-degree is unbounded along a
family of rings of growing "length".  The usual witness is `∏ₙ Mₙ(k)` (Kaplansky / Amitsur–
Levitzki), but proving `Mₙ(k)` PI needs the standard identity `s_{2n}`, which is expensive.  The
family `UT_{d+1}(𝔽₂)` of upper triangular matrices (`DartLean/Slop/Products/PiUpperTriangular.lean`) does the
same job far more cheaply, in both directions:

* **each factor is PI**, by the product of `m` commutators
  `[x₀,x₁][x₂,x₃]⋯[x_{2m-2},x_{2m-1}]`: a commutator of upper triangular matrices is strictly
  upper triangular (the diagonal homomorphism lands in a commutative ring), and a product of `m`
  strictly upper triangular `m × m` matrices is `0`
  (`UpperTri.listProd_eq_zero_of_band_one`).  Nondegeneracy re-uses this file's own
  `P51.coeff_listProd_eq_one`, since the `m` commutators sit over pairwise disjoint variable
  blocks.
* **the product is not PI**, by the standard matrix-unit substitution: given any candidate
  identity `P` with a coefficient `1` at a word `w` of length `d`, substitute for the letter `j`
  the sum of the matrix units `e_{t,t+1}` over the positions `t` of `w` carrying `j`
  (`UpperTri.sub`), inside the factor `UT_{d+1}(𝔽₂)`.  By `UpperTri.prod_map_sub_apply` a word `u`
  then evaluates to a matrix whose `(0, d)` entry is `1` if `u = w` and `0` otherwise — the whole
  point of the construction being that a length-`d` path from `0` to `d` has to spell out `w`
  exactly.  So the `(0, d)` entry of `P` evaluated there is `P.coeff w = 1 ≠ 0`, and `P` is not an
  identity of the product. -/

namespace P51UT

open UpperTri

/-- The commutator polynomial `x₀x₁ - x₁x₀`. -/
noncomputable def comm2 : FreeIntAlgebra 2 :=
  MonoidAlgebra.single (FreeMonoid.of 0 * FreeMonoid.of 1) (1 : ℤ)
    - MonoidAlgebra.single (FreeMonoid.of 1 * FreeMonoid.of 0) (1 : ℤ)

theorem coeff_comm2 : comm2.coeff (FreeMonoid.of 0 * FreeMonoid.of 1) = 1 := by
  simp [comm2, MonoidAlgebra.coeff_single, P51.words_ne]

/-- `comm2` is monic: both words of `x₀x₁ - x₁x₀` have length `2`. -/
theorem comm2_monic : ∀ v ∈ comm2.coeff.support,
    v.toList.length ≤ (FreeMonoid.of 0 * FreeMonoid.of 1 : FreeMonoid (Fin 2)).toList.length :=
  P51.commutator_monic

theorem evalPI_comm2 {R : Type*} [Ring R] (r : Fin 2 → R) :
    evalPI r comm2 = r 0 * r 1 - r 1 * r 0 := by
  simp [comm2, evalPI, MonoidAlgebra.lift_single, FreeMonoid.lift_apply]

/-- The `j`-th block `{2j, 2j+1}` of variables. -/
def emb (m : ℕ) (j : Fin m) (t : Fin 2) : Fin (2 * m) :=
  ⟨2 * (j : ℕ) + (t : ℕ), by have h1 := j.isLt; have h2 := t.isLt; omega⟩

theorem emb_injective (m : ℕ) (j : Fin m) : Function.Injective (emb m j) := by
  intro t t' h
  have hv := congrArg Fin.val h
  simp only [emb] at hv
  exact Fin.ext (by omega)

theorem emb_disjoint (m : ℕ) {j j' : Fin m} (hjj : j ≠ j') :
    Disjoint (Set.range (emb m j)) (Set.range (emb m j')) := by
  rw [Set.disjoint_left]
  rintro x ⟨t, rfl⟩ ⟨t', ht'⟩
  have hv := congrArg Fin.val ht'
  simp only [emb] at hv
  have h1 := t.isLt
  have h2 := t'.isLt
  exact hjj (Fin.ext (by omega)).symm

/-- The `j`-th commutator, in the `j`-th block of variables. -/
noncomputable def Qpoly (m : ℕ) (j : Fin m) : FreeIntAlgebra (2 * m) :=
  MonoidAlgebra.mapDomainRingHom ℤ (FreeMonoid.map (emb m j)) comm2

/-- The witness word of the `j`-th block. -/
noncomputable def vword (m : ℕ) (j : Fin m) : FreeMonoid (Fin (2 * m)) :=
  FreeMonoid.map (emb m j) (FreeMonoid.of 0 * FreeMonoid.of 1)

end P51UT

open P51UT in
/-- **Upper triangular `m × m` matrices satisfy a polynomial identity**: the product of `m`
commutators over disjoint variable blocks. -/
theorem P_51_UT (m : ℕ) (K : Type u) [CommRing K] : P_51 (UpperTri.UT m K) := by
  classical
  refine ⟨2 * m, ((Finset.univ : Finset (Fin m)).toList.map (Qpoly m)).prod,
    ⟨((Finset.univ : Finset (Fin m)).toList.map (vword m)).prod, ?_, ?_⟩, ?_⟩
  · refine P51.coeff_listProd_eq_one (fun j => Set.range (emb m j)) (Qpoly m) (vword m)
      (fun j => P51.suppIn_mapDomain _ _) (fun j => P51.lettersIn_map _ _)
      (fun j => by
        rw [Qpoly, vword, P51.coeff_mapDomain_map _ (emb_injective m j), coeff_comm2]) _ ?_
    exact (Finset.nodup_toList _).imp fun {j j'} h => emb_disjoint m h
  · -- Monicity: each block is a relabeled copy of the (monic) commutator, and the per-block
    -- bounds add up along the ordered product.
    refine P51.length_le_of_mem_support_listProd (Qpoly m) (vword m) _ fun j _ => ?_
    rw [Qpoly, vword]
    exact P51.length_le_of_mem_support_mapDomain (emb m j) comm2 comm2_monic
  · intro r
    rw [map_list_prod]
    refine UpperTri.listProd_eq_zero_of_band_one _ (by simp) fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hy
    rw [Qpoly, P51.evalPI_mapDomain, evalPI_comm2]
    exact UpperTri.band_one_commutator _ _

/-- **The product of the family is not a PI ring.**  Any candidate identity is defeated in the
factor whose size matches the length of its witness word. -/
theorem not_P_51_UTProd : ¬ P_51 UpperTri.UTProd.{u} := by
  classical
  rintro ⟨N, P, ⟨w, hw, -⟩, hid⟩
  set W : List (Fin N) := FreeMonoid.toList w with hW
  set d : ℕ := W.length with hd
  set wf : ℕ → Option (Fin N) := fun k => W[k]? with hwf
  -- the substitution, concentrated in the coordinate `d`
  set subElt : Fin N → UpperTri.UTFactor.{u} (ULift.up d) := fun j =>
    ⟨UpperTri.sub d wf j UpperTri.F2.{u}, UpperTri.sub_mem_UT _ _ _⟩ with hsubElt
  set r : Fin N → UpperTri.UTProd.{u} := fun j =>
    Function.update (0 : UpperTri.UTProd.{u}) (ULift.up d) (subElt j) with hr
  have hcoord : ∀ j, r j (ULift.up d) = subElt j := fun j => by
    simp [hr]
  -- evaluate the identity in that coordinate, then read it inside the matrix ring
  have h1 : evalPI subElt P = 0 := by
    have hev := evalPI_map (Pi.evalRingHom (fun i => UpperTri.UTFactor.{u} i) (ULift.up d)) r P
    rw [hid r, map_zero] at hev
    have hfun : (fun j => (Pi.evalRingHom (fun i => UpperTri.UTFactor.{u} i) (ULift.up d)) (r j))
        = subElt := funext hcoord
    rw [hfun] at hev
    exact hev.symm
  have h2 : evalPI (fun j => UpperTri.sub d wf j UpperTri.F2.{u}) P = 0 := by
    have := evalPI_map (UpperTri.UT (d + 1) UpperTri.F2.{u}).subtype subElt P
    rw [h1] at this
    simpa using this.symm
  -- the `(0, d)` entry of the evaluation is the coefficient of `w`
  set jd : Fin (d + 1) := ⟨d, by omega⟩ with hjd
  set φ : Matrix (Fin (d + 1)) (Fin (d + 1)) UpperTri.F2.{u} →+ UpperTri.F2.{u} :=
    { toFun := fun M => M 0 jd, map_zero' := rfl, map_add' := fun _ _ => rfl } with hφ
  have hword : ∀ u : FreeMonoid (Fin N),
      φ (FreeMonoid.lift (fun j => UpperTri.sub d wf j UpperTri.F2.{u}) u)
        = if u = w then 1 else 0 := by
    intro u
    have hlift : FreeMonoid.lift (fun j => UpperTri.sub d wf j UpperTri.F2.{u}) u
        = ((FreeMonoid.toList u).map fun j => UpperTri.sub d wf j UpperTri.F2.{u}).prod :=
      FreeMonoid.lift_apply _ _
    change (FreeMonoid.lift (fun j => UpperTri.sub d wf j UpperTri.F2.{u}) u) 0 jd = _
    rw [hlift, UpperTri.prod_map_sub_apply d wf]
    by_cases hu : u = w
    · subst hu
      rw [ite_eq_left ⟨by simp [hjd, hd, hW], by simp [hd, hW],
        (UpperTri.matches_iff_eq (by rw [hW])).mpr rfl⟩, ite_eq_left rfl]
    · rw [ite_eq_right hu, ite_eq_right ?_]
      rintro ⟨h3, h4, h5⟩
      refine hu ?_
      have hlen : (FreeMonoid.toList u).length = W.length := by
        have h3' : d = 0 + (FreeMonoid.toList u).length := h3
        omega
      exact FreeMonoid.ext ((UpperTri.matches_iff_eq hlen).mp h5)
  have hsum : φ (evalPI (fun j => UpperTri.sub d wf j UpperTri.F2.{u}) P)
      = ((P.coeff w : ℤ) : UpperTri.F2.{u}) := by
    rw [evalPI_apply, map_finsuppSum]
    rw [Finsupp.sum_eq_single w
      (fun b _ hb => by rw [map_zsmul, hword b, ite_eq_right hb, smul_zero]) (fun _ => by simp)]
    rw [map_zsmul, hword w, ite_eq_left rfl, zsmul_eq_mul, mul_one]
  rw [h2, map_zero, hw] at hsum
  have hone : ((1 : ℤ) : UpperTri.F2.{u}) = 0 := hsum.symm
  rw [Int.cast_one] at hone
  exact one_ne_zero hone

/-! ### Matrix rings and Morita invariance (`MP_2`/`MP_1`) — both TRUE, **proved**

DART-unrecorded (`METAPROP_000001`/`METAPROP_000002` have no record for `PROP_000051`); proved (`MP_2_P_51`, `MP_1_P_51` below).

**Route: Regev's counting argument, run over `ℤ`** (A. Regev, *Existence of identities in `A ⊗ B`*,
Israel J. Math. **11** (1972) 131–152; Giambruno–Zaicev, *Polynomial Identities and Asymptotic
Methods*, Ch. 4), in three files:

* `DartLean/Slop/PI/PILatyshev.lean` — Latyshev's lemma: with a multilinear identity whose coefficient
  at the identity word is `1` (`P51.exists_multilinear`), every ordered product of `m` elements is,
  uniformly in the substitution, an integral combination of products along `d`-irreducible
  permutations (no block factorization with strictly decreasing heads).
* `DartLean/Slop/PI/PIGoodPermCount.lean` — there are at most `d^m · d^m` such permutations
  (colour positions by the longest decreasing subsequence ending there; the position and value
  colourings determine the permutation).
* `DartLean/Slop/PI/PIMatrixRegev.lean` — a multilinear `b : S_m → ℤ` is an identity of `Mₙ(R)` once
  it solves an integer linear system with `≤ n^{2m+2} d^{2m}` equations in `m!` unknowns (expand
  over matrix units); Siegel's lemma gives a nonzero solution for large `m`.

**Monicity over `ℤ`.**  A nonzero integral kernel vector need not have a unit coordinate, but
the kernel is saturated (dividing a solution by the gcd of its entries gives a solution), and the
set of multilinear identities of `Mₙ(R)` is closed under relabeling the variables; Bézout plus
averaging relabelings then gives an identity with coefficient exactly `1` at the identity word,
which is monic because every word of a multilinear polynomial has the same length
(`P51.Regev.exists_primitive`, `P51.Regev.exists_identity_one`).  The PI structure theory
(Kaplansky, Amitsur embedding, McConnell–Robson 13.4.8) is not needed.

`MP_1` then follows from `MP_1_of_MP_2_and_MP_8` and `MP_8_P_51`. -/

/-- **`MP_2` for `P_51`, on commutative input** — `Mₙ(R)` is a PI ring for every commutative `R`.
The general case is `MP_2_P_51` below. -/
theorem MP_2_P_51_of_comm {R : Type u} [CommRing R] (n : ℕ) :
    P_51.left (Matrix (Fin n) (Fin n) R) :=
  P51.P_51_matrix R n

/-- **Matrix rings.**  `Mₙ(R)` is a PI ring whenever `R` is (Regev), with a monic identity over
`ℤ`; see `DartLean/Slop/PI/PIMatrixRegev.lean`. -/
@[dart_metaproperty]
theorem MP_2_P_51 : MP_2 P_51 := fun {_} _ n _ h => P51.Regev.P_51_matrix_of_P_51 h n

/-- **Morita invariance**, from `MP_2_P_51` and `MP_8_P_51`. -/
@[dart_metaproperty]
theorem MP_1_P_51 : MP_1 P_51 := MP_1_of_MP_2_and_MP_8 MP_2_P_51 MP_8_P_51

end DartLean
