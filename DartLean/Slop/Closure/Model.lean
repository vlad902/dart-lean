module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_162.Def
public import DartLean.Slop.RingTheorems.T_100094
public import DartLean.Slop.Closure.Sound
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.Completion.CompletionRelation

@[expose] public section

/-!
# The ring-property closure for real rings

`Tables` holds the rings and properties the closure's data refers to by number, and
`Tables.interp` reads the data as statements about them. The lemmas here turn the repository's
declarations into the validity facts `DartLean.Closure.closure_sound` needs:

* a property fact about `R_n` gives a unit (`Tables.holds_true`, `Tables.holds_false`);
* a ring theorem `H → C` (or `H ↔ C`) for every ring gives its schemas and their left/right mirror
  (`Tables.ruleSchemas_valid`); symmetric properties and anti-automorphic rings (`P_162`, which
  commutative rings have) give the rules `Tables.rule_symm` and `Tables.rule_anti`, and a property
  whose definition includes commutativity gives `Tables.rule_comm`;
* a ring relation gives links (`Tables.linkValid_has`, `Tables.linkValid_lacks`);
* a statement `E → S → S'` about the members of one ring gives a ring schema
  (`Tables.ringSchema_imp₂`, or `Tables.ringSchema_imp` for `S → S'`).

Besides properties, the tables hold *value statements* (`Tables.val`), such as
`ringClassicalKrullDim R = 1`, read through `valSide`: on the right, the statement about `Rᵐᵒᵖ`.
A value statement is about every ring. A statement about one ring's members, such as
`(Ring.jacobson R_216 : Set R_216) = ↑R_216.m` or, for a family, `Cardinal.mk (R_10 prm) =
↑prm.p ^ prm.k`, is a *local* statement of that ring (`RingEntry.locals`): atom `T.nAtoms + j` at
ring `n` is ring `n`'s local statement `j` (`Tables.loc`), whatever the side. Rules are about every
ring, so their formulas must stay below `T.nAtoms` (`Fml.atomsBelow`, checked by evaluation);
local statements enter only through ring schemas (`Tables.ringSchema_imp`, `ringSchema_imp₂`) and
units.

Everything lives at universe 0: a family `R_n` is read at `R_n.Param.{0}`.
-/

namespace DartLean.Closure

universe u

/-- A binary tree. Entry `c ≥ 1` sits at the path given by `c`'s bits, low bit first, stopping
when what is left is `1`; lookups only divide by two, which the kernel does quickly. -/
inductive BTree (α : Type u) where
  | leaf
  | node (l : BTree α) (x : α) (r : BTree α)

/-- The entry with code `c`, or `d` if there is none. -/
def BTree.get {α : Type u} (d : α) : BTree α → Nat → α
  | .leaf, _ => d
  | .node l x r, c => if c = 1 then x else if c % 2 = 0 then l.get d (c / 2) else r.get d (c / 2)

/-- A ring of the closure's tables: a family of nontrivial rings over `Param`. A single ring has
`Param = PUnit`; a family `R_n` has `Param = ULift R_n.Param`. `locals` holds the ring's local
statements, each about a member: entry `j` of the data is code `j + 1` of the tree. -/
structure RingEntry where
  Param : Type 1
  carrier : Param → Type
  [ring : ∀ p, Ring (carrier p)]
  [nontrivial : ∀ p, Nontrivial (carrier p)]
  locals : BTree (Param → Prop) := .leaf

attribute [instance] RingEntry.ring RingEntry.nontrivial

instance : Inhabited RingEntry := ⟨{ Param := PUnit, carrier := fun _ => ℤ }⟩

instance : Inhabited RingProperty.{0} := ⟨⟨fun _ _ => True, fun _ h => h⟩⟩

/-- Property `P` on side `right` (`true` for the right, `false` for the left). -/
def sideOf : Bool → RingProperty.{0} → (R : Type) → [Ring R] → Prop
  | false, P, R, _ => P.left R
  | true, P, R, _ => P.right R

/-- A statement about rings, such as a subset or dimension value (`ringClassicalKrullDim R = 1`). -/
abbrev Pred := (R : Type) → [Ring R] → Prop

instance : Inhabited Pred := ⟨fun _ _ => True⟩

/-- A statement `Q` about `R` (`right = false`) or about `Rᵐᵒᵖ` (`right = true`). -/
def valSide : Bool → Pred → (R : Type) → [Ring R] → Prop
  | false, Q, R, _ => Q R
  | true, Q, R, _ => Q Rᵐᵒᵖ

/-- `sideOf` on the opposite ring is the other side. -/
theorem sideOf_not (r : Bool) (P : RingProperty.{0}) (R : Type) [Ring R] :
    sideOf (!r) P R ↔ sideOf r P Rᵐᵒᵖ := by
  cases r
  · exact Iff.rfl
  · exact RingProperty.left_iff_right_op R

/-- The meta-property moving properties along relations of kind `k`. -/
def MPsem : RelKind → RingProperty.{0} → Prop
  | .morita, P => MP_1.{0} P
  | .matrix, P => MP_2.{0} P
  | .subring, P => MP_3.{0} P
  | .image, P => MP_4.{0} P
  | .corner, P => MP_7.{0} P
  | .fullCorner, P => MP_8.{0} P
  | .localization, P => MP_9.{0} P
  | .polynomial, P => MP_12.{0} P
  | .powerSeries, P => MP_14.{0} P
  | .completion, P => MP_13.{0} P
  | .center, P => MP_10.{0} P

/-- `A` is related to `B` by a relation of kind `k`. A localization needs `B` commutative, with `B`'s ring
structure the one coming from that commutative ring. -/
def RelSem (k : RelKind) (A B : Type) [Ring A] [iB : Ring B] : Prop :=
  match k with
  | .morita => MoritaEqTo A B
  | .matrix => MatrixRingOf A B
  | .subring => SubringOf A B
  | .image => ImageOf A B
  | .corner => CornerOf A B
  | .fullCorner => FullCornerOf A B
  | .localization => ∃ c : CommRing B, c.toRing = iB ∧ LocalizationOf A B
  | .polynomial => PolynomialRingOf A B
  | .powerSeries => PowerSeriesOf A B
  | .completion => CompletionOf A B
  | .center => CenterOf A B

/-- A property with the meta-property of `k` moves from `B` to `A` along a relation of kind `k`,
on either side. -/
theorem RelSem.transfer {k : RelKind} {P : RingProperty.{0}} {A B : Type} [Ring A] [Ring B]
    [Nontrivial A] (hP : MPsem k P) (h : RelSem k A B) : ∀ r, sideOf r P B → sideOf r P A := by
  intro r
  cases k <;> cases r
  · exact MoritaEqTo.left_of_MP_1 hP h
  · exact MoritaEqTo.left_of_MP_1 hP h.op
  · exact MatrixRingOf.left_of_MP_2 hP h
  · exact MatrixRingOf.left_of_MP_2 hP h.op
  · exact SubringOf.left_of_MP_3 hP h
  · exact SubringOf.left_of_MP_3 hP h.op
  · exact ImageOf.left_of_MP_4 hP h
  · exact ImageOf.left_of_MP_4 hP h.op
  · exact CornerOf.left_of_MP_7 hP h
  · exact CornerOf.left_of_MP_7 hP h.op
  · exact FullCornerOf.left_of_MP_8 hP h
  · exact FullCornerOf.left_of_MP_8 hP h.op
  · obtain ⟨c, hc, h⟩ := h
    subst hc
    exact LocalizationOf.left_of_MP_9 hP h
  · obtain ⟨c, hc, h⟩ := h
    subst hc
    exact LocalizationOf.left_of_MP_9 hP h.op
  · exact PolynomialRingOf.left_of_MP_12 hP h
  · exact PolynomialRingOf.left_of_MP_12 hP h.op
  · exact PowerSeriesOf.left_of_MP_14 hP h
  · exact PowerSeriesOf.left_of_MP_14 hP h.op
  · exact CompletionOf.left_of_MP_13 hP h
  · exact CompletionOf.right_of_MP_13 hP h
  · exact CenterOf.left_of_MP_10 hP h
  · exact CenterOf.left_of_MP_10 hP h.op

/-- An image of a commutative ring `B`, or a ring isomorphic to `B[X]`, is a finitely generated
commutative `B`-algebra, so one lacking `P` while `B` has it (on the same side) refutes `MP_15`. -/
theorem RelSem.not_MP_15 {k : RelKind} {P : RingProperty.{0}} {A B : Type} [Ring A] [Ring B]
    [Nontrivial A] [Nontrivial B] (hk : k = .image ∨ k = .polynomial) (h : RelSem k A B)
    (hc : IsMulCommutative B) (r : Bool) (hB : sideOf r P B) (hA : ¬ sideOf r P A) :
    ¬ MP_15.{0} P := by
  intro hP
  let : CommRing B := IsMulCommutative.instCommRing
  have hcA : IsMulCommutative A := by
    rcases hk with rfl | rfl
    · obtain ⟨f, hf⟩ := h
      exact (hf : Function.Surjective (f : B →* A)).isMulCommutative
    · obtain ⟨φ⟩ := h
      exact φ.symm.toMulEquiv.surjective.isMulCommutative
  let : CommRing A := IsMulCommutative.instCommRing
  have toLeft : ∀ (R : Type) [CommRing R], sideOf r P R ↔ P.left R := by
    intro R _
    cases r
    · rfl
    · exact ⟨fun h => P.well_defined (RingEquiv.toOpposite R).symm h,
        fun h => P.well_defined (RingEquiv.toOpposite R) h⟩
  have hB' : P.left B := (toLeft B).1 hB
  have hA' : ¬ P.left A := fun h => hA ((toLeft A).2 h)
  rcases hk with rfl | rfl
  · obtain ⟨f, hf⟩ := h
    let := f.toAlgebra
    have : Algebra.FiniteType B A := RingHom.FiniteType.of_surjective f hf
    exact hA' (hP A hB')
  · obtain ⟨φ⟩ := h
    exact hA' (P.well_defined φ.symm (hP (Polynomial B) hB'))

theorem MoritaEqTo.relSem_symm {A B : Type} [Ring A] [Ring B] (h : RelSem .morita A B) :
    RelSem .morita B A :=
  MoritaEqTo.symm h

/-- The closure's tables: entry `n` of the data is code `n + 1` of the trees. Atom `m` is property
`m` when `m < nProps`, value statement `m - nProps` when `m < nProps + nVals` (`nAtoms`), and
otherwise the ring's local statement `m - nAtoms`. -/
structure Tables where
  rings : BTree RingEntry
  props : BTree RingProperty.{0}
  nProps : Nat
  vals : BTree Pred
  nVals : Nat

namespace Tables

variable (T : Tables)

/-- Ring `n`. -/
def ring (n : Nat) : RingEntry := T.rings.get default (n + 1)

/-- Property `m`. -/
def prop (m : Nat) : RingProperty.{0} := T.props.get default (m + 1)

/-- Value statement `k`. -/
def val (k : Nat) : Pred := T.vals.get default (k + 1)

/-- The number of atoms that mean the same at every ring: properties and value statements. -/
def nAtoms : Nat := T.nProps + T.nVals

/-- Ring `n`'s local statement `j`, about its member `p`; `False` where there is none. -/
def loc (n j : Nat) (p : (T.ring n).Param) : Prop :=
  (T.ring n).locals.get (fun _ => False) (j + 1) p

/-- Atom `m` (below `nAtoms`) on side `right` at the ring `R`. -/
def atom (m : Nat) (right : Bool) (R : Type) [Ring R] : Prop :=
  if m < T.nProps then sideOf right (T.prop m) R else valSide right (T.val (m - T.nProps)) R

/-- The closure's data read through the tables: an atom below `nAtoms` at the member's ring, a
local atom by the member's ring's local statement, ignoring the side. -/
def interp : Interp.{1} where
  Member n := (T.ring n).Param
  sat n p m r :=
    if m < T.nAtoms then T.atom m r ((T.ring n).carrier p) else T.loc n (m - T.nAtoms) p
  mp k m := m < T.nProps ∧ MPsem k (T.prop m)

variable {T} in
theorem atom_prop {m : Nat} (hm : m < T.nProps) (r : Bool) (R : Type) [Ring R] :
    T.atom m r R = sideOf r (T.prop m) R := by simp [atom, hm]

variable {T} in
theorem sat_of_lt {n m : Nat} (hm : m < T.nAtoms) (p : (T.ring n).Param) (r : Bool) :
    T.interp.sat n p m r = T.atom m r ((T.ring n).carrier p) := by
  simp [interp, hm]

variable {T} in
theorem sat_prop {n m : Nat} (hm : m < T.nProps) (p : (T.ring n).Param) (r : Bool) :
    T.interp.sat n p m r = sideOf r (T.prop m) ((T.ring n).carrier p) := by
  rw [sat_of_lt (Nat.lt_of_lt_of_le hm (Nat.le_add_right _ _)), atom_prop hm]

/-! ### Units -/

variable {T}

theorem holds_true {n m : Nat} {r : Bool}
    (h : ∀ p, T.interp.sat n p m r) : T.interp.Holds ⟨n, m, r⟩ true :=
  fun p => iff_of_true (h p) rfl

theorem holds_false {n m : Nat} {r : Bool}
    (h : ∀ p, ¬ T.interp.sat n p m r) : T.interp.Holds ⟨n, m, r⟩ false :=
  fun p => iff_of_false (h p) Bool.false_ne_true

/-! ### Rules -/

variable (T)

/-- What formula `f` says about the ring `R`. -/
def den (R : Type) [Ring R] : Fml → Prop
  | .atom m r => T.atom m r R
  | .not f => ¬ den R f
  | .and f g => den R f ∧ den R g
  | .or f g => den R f ∨ den R g

/-- The rule `H → C` (`H ↔ C` when `iff`) holds for every nontrivial ring. -/
def Rule (H C : Fml) (iff : Bool) : Prop :=
  ∀ (R : Type) [Ring R] [Nontrivial R], match iff with
    | false => T.den R H → T.den R C
    | true => (T.den R H ↔ T.den R C)

/-- Clause `c` holds at the ring `R`. -/
def ClauseSat (R : Type) [Ring R] (c : Schema) : Prop :=
  ∃ l ∈ c, (T.atom l.prop l.right R ↔ l.pos = true)

variable {T}

/-- The value statements `k ∈ inv` read the same on `R` and on `Rᵐᵒᵖᵐᵒᵖ`, so a rule's mirror may
take them off the right side (`Fml.swapOK`). -/
def OpOpInv (T : Tables) (inv : List Nat) : Prop :=
  ∀ k ∈ inv, ∀ (R : Type) [Ring R], T.val k R ↔ T.val k Rᵐᵒᵖᵐᵒᵖ

theorem opOpInv_nil : T.OpOpInv [] := fun _ h => absurd h List.not_mem_nil

theorem opOpInv_cons {k : Nat} {inv : List Nat}
    (hk : ∀ (R : Type) [Ring R], T.val k R ↔ T.val k Rᵐᵒᵖᵐᵒᵖ) (h : T.OpOpInv inv) :
    T.OpOpInv (k :: inv) := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl | hj
  exacts [hk, h j hj]

theorem atom_not {inv : List Nat} (hinv : T.OpOpInv inv) {m : Nat} {r : Bool}
    (h : (m < T.nProps || !r || inv.contains (m - T.nProps)) = true) (R : Type) [Ring R] :
    T.atom m (!r) R ↔ T.atom m r Rᵐᵒᵖ := by
  by_cases hm : m < T.nProps
  · rw [atom_prop hm, atom_prop hm]
    exact sideOf_not r (T.prop m) R
  · cases r
    · simp only [atom, hm, ↓reduceIte]
      exact Iff.rfl
    · have hk : m - T.nProps ∈ inv := by simpa [hm] using h
      simp only [atom, hm, ↓reduceIte, Bool.not_true, valSide]
      exact hinv _ hk R

theorem den_swap {inv : List Nat} (hinv : T.OpOpInv inv) (R : Type) [Ring R] :
    ∀ f : Fml, f.swapOK T.nProps inv = true → (T.den R f.swap ↔ T.den Rᵐᵒᵖ f)
  | .atom m r, h => atom_not hinv h R
  | .not f, h => not_congr (den_swap hinv R f h)
  | .and f g, h => by
    simp only [Fml.swapOK, Bool.and_eq_true] at h
    exact and_congr (den_swap hinv R f h.1) (den_swap hinv R g h.2)
  | .or f g, h => by
    simp only [Fml.swapOK, Bool.and_eq_true] at h
    exact or_congr (den_swap hinv R f h.1) (den_swap hinv R g h.2)

theorem clauseSat_prod {R : Type} [Ring R] {A B : List Schema}
    (h : (∀ a ∈ A, T.ClauseSat R a) ∨ (∀ b ∈ B, T.ClauseSat R b)) :
    ∀ c ∈ clauseProd A B, T.ClauseSat R c := by
  intro c hc
  obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
  rcases h with h | h
  · obtain ⟨l, hl, hs⟩ := h a ha
    exact ⟨l, List.mem_append_left _ hl, hs⟩
  · obtain ⟨l, hl, hs⟩ := h b hb
    exact ⟨l, List.mem_append_right _ hl, hs⟩

theorem clauses_sound (R : Type) [Ring R] :
    ∀ (f : Fml) (b : Bool), (T.den R f ↔ b = true) → ∀ c ∈ f.clauses b, T.ClauseSat R c
  | .atom m r, b, h => by
    intro c hc
    simp only [Fml.clauses, List.mem_singleton] at hc
    subst hc
    exact ⟨_, List.mem_singleton_self _, h⟩
  | .not f, b, h => by
    simp only [Fml.clauses]
    refine clauses_sound R f (!b) ?_
    simp only [den] at h
    cases b <;> simp only [Bool.not_false, Bool.not_true] <;> constructor <;> intro h' <;>
      simp_all
  | .and f g, true, h => by
    simp only [Fml.clauses]
    have h' : T.den R f ∧ T.den R g := by simpa only [den] using h.2 rfl
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact clauses_sound R f true (iff_of_true h'.1 rfl) c hc
    · exact clauses_sound R g true (iff_of_true h'.2 rfl) c hc
  | .and f g, false, h => by
    simp only [Fml.clauses]
    have h' : ¬ (T.den R f ∧ T.den R g) := fun hfg => Bool.false_ne_true (h.1 (by simpa only [den]))
    refine clauseSat_prod ?_
    by_cases hf : T.den R f
    · exact .inr (clauses_sound R g false (iff_of_false (fun hg => h' ⟨hf, hg⟩)
        Bool.false_ne_true))
    · exact .inl (clauses_sound R f false (iff_of_false hf Bool.false_ne_true))
  | .or f g, true, h => by
    simp only [Fml.clauses]
    have h' : T.den R f ∨ T.den R g := by simpa only [den] using h.2 rfl
    refine clauseSat_prod ?_
    rcases h' with hf | hg
    · exact .inl (clauses_sound R f true (iff_of_true hf rfl))
    · exact .inr (clauses_sound R g true (iff_of_true hg rfl))
  | .or f g, false, h => by
    simp only [Fml.clauses]
    have h' : ¬ (T.den R f ∨ T.den R g) := fun hfg => Bool.false_ne_true (h.1 (by simpa only [den]))
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact clauses_sound R f false (iff_of_false (fun hf => h' (.inl hf))
        Bool.false_ne_true) c hc
    · exact clauses_sound R g false (iff_of_false (fun hg => h' (.inr hg))
        Bool.false_ne_true) c hc

theorem impSchemas_sound {R : Type} [Ring R] {H C : Fml} (h : T.den R H → T.den R C) :
    ∀ c ∈ impSchemas H C, T.ClauseSat R c := by
  refine clauses_sound R _ true (iff_of_true ?_ rfl)
  change ¬ T.den R H ∨ T.den R C
  by_cases hH : T.den R H
  · exact .inr (h hH)
  · exact .inl hH

theorem rule_swap {inv : List Nat} (hinv : T.OpOpInv inv) {H C : Fml} {iff : Bool}
    (hH : H.swapOK T.nProps inv = true) (hC : C.swapOK T.nProps inv = true) (h : T.Rule H C iff) :
    T.Rule H.swap C.swap iff := by
  intro R _ _
  have h' := h Rᵐᵒᵖ
  cases iff
  · intro hH'
    exact (den_swap hinv R C hC).2 (h' ((den_swap hinv R H hH).1 hH'))
  · exact (den_swap hinv R H hH).trans (h'.trans (den_swap hinv R C hC).symm)

theorem atomsBelow_swap (N : Nat) : ∀ f : Fml, f.swap.atomsBelow N = f.atomsBelow N
  | .atom _ _ => rfl
  | .not f => atomsBelow_swap N f
  | .and f g => by simp only [Fml.swap, Fml.atomsBelow, atomsBelow_swap N f, atomsBelow_swap N g]
  | .or f g => by simp only [Fml.swap, Fml.atomsBelow, atomsBelow_swap N f, atomsBelow_swap N g]

theorem clauseProd_below {N : Nat} {A B : List Schema} (hA : ∀ c ∈ A, ∀ l ∈ c, l.prop < N)
    (hB : ∀ c ∈ B, ∀ l ∈ c, l.prop < N) : ∀ c ∈ clauseProd A B, ∀ l ∈ c, l.prop < N := by
  intro c hc
  obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
  intro l hl
  rcases List.mem_append.1 hl with hl | hl
  exacts [hA a ha l hl, hB b hb l hl]

theorem clauses_below {N : Nat} :
    ∀ (f : Fml) (b : Bool), f.atomsBelow N = true → ∀ c ∈ f.clauses b, ∀ l ∈ c, l.prop < N
  | .atom m r, b, h => by
    intro c hc l hl
    simp only [Fml.clauses, List.mem_singleton] at hc
    subst hc
    rw [List.mem_singleton] at hl
    subst hl
    simpa [Fml.atomsBelow] using h
  | .not f, b, h => clauses_below f (!b) h
  | .and f g, true, h => by
    simp only [Fml.atomsBelow, Bool.and_eq_true] at h
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    exacts [clauses_below f true h.1 c hc, clauses_below g true h.2 c hc]
  | .and f g, false, h => by
    simp only [Fml.atomsBelow, Bool.and_eq_true] at h
    exact clauseProd_below (clauses_below f false h.1) (clauses_below g false h.2)
  | .or f g, true, h => by
    simp only [Fml.atomsBelow, Bool.and_eq_true] at h
    exact clauseProd_below (clauses_below f true h.1) (clauses_below g true h.2)
  | .or f g, false, h => by
    simp only [Fml.atomsBelow, Bool.and_eq_true] at h
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    exacts [clauses_below f false h.1 c hc, clauses_below g false h.2 c hc]

theorem impSchemas_below {N : Nat} {H C : Fml} (hH : H.atomsBelow N = true)
    (hC : C.atomsBelow N = true) : ∀ s ∈ impSchemas H C, ∀ l ∈ s, l.prop < N :=
  clauses_below (.or (.not H) C) true (by simp [Fml.atomsBelow, hH, hC])

/-- A rule whose formulas stay below `N` has schemas whose literals do. -/
theorem ruleSchemas_below {N nProps : Nat} {inv : List Nat} {H C : Fml} {iff : Bool}
    (hb : (H.atomsBelow N && C.atomsBelow N) = true) :
    ∀ s ∈ ruleSchemas nProps inv H C iff, ∀ l ∈ s, l.prop < N := by
  obtain ⟨hH, hC⟩ := Bool.and_eq_true_iff.mp hb
  have hH' : H.swap.atomsBelow N = true := (atomsBelow_swap N H).trans hH
  have hC' : C.swap.atomsBelow N = true := (atomsBelow_swap N C).trans hC
  intro s hs
  simp only [ruleSchemas, List.mem_append] at hs
  rcases hs with (hs | hs) | hs
  · exact impSchemas_below hH hC s hs
  · split at hs
    · exact impSchemas_below hH' hC' s hs
    · simp at hs
  · split at hs
    · simp only [List.mem_append] at hs
      rcases hs with hs | hs
      · exact impSchemas_below hC hH s hs
      · split at hs
        · exact impSchemas_below hC' hH' s hs
        · simp at hs
    · simp at hs

theorem schemaValid_of {s : Schema} (hb : ∀ l ∈ s, l.prop < T.nAtoms)
    (h : ∀ (R : Type) [Ring R] [Nontrivial R], T.ClauseSat R s) : T.interp.SchemaValid s := by
  intro n (p : (T.ring n).Param)
  obtain ⟨l, hl, hs⟩ := @h ((T.ring n).carrier p) ((T.ring n).ring p) ((T.ring n).nontrivial p)
  refine ⟨l, hl, ?_⟩
  change T.interp.sat n p l.prop l.right ↔ _
  rw [sat_of_lt (hb l hl)]
  exact hs

/-- **A rule's schemas are valid**, with its left/right mirror, when its formulas mention no local
atom. -/
theorem ruleSchemas_valid {inv : List Nat} (hinv : T.OpOpInv inv) {H C : Fml} {iff : Bool}
    (hb : (H.atomsBelow T.nAtoms && C.atomsBelow T.nAtoms) = true)
    (h : T.Rule H C iff) : ∀ s ∈ ruleSchemas T.nProps inv H C iff, T.interp.SchemaValid s := by
  intro s hs
  refine schemaValid_of (ruleSchemas_below hb s hs) fun R _ _ => ?_
  revert s
  suffices ∀ s ∈ ruleSchemas T.nProps inv H C iff, T.ClauseSat R s from this
  have imp : ∀ {H C : Fml} {iff : Bool}, T.Rule H C iff → T.Rule H C false := by
    intro H C iff h R _ _
    cases iff
    · exact h R
    · exact (h R).1
  have rev : ∀ {H C : Fml}, T.Rule H C true → T.Rule C H false :=
    fun h R _ _ => (h R).2
  intro s hs
  simp only [ruleSchemas, List.mem_append] at hs
  by_cases hm : (H.swapOK T.nProps inv && C.swapOK T.nProps inv) = true
  · obtain ⟨hH, hC⟩ := Bool.and_eq_true_iff.mp hm
    simp only [hm, ↓reduceIte] at hs
    rcases hs with (hs | hs) | hs
    · exact impSchemas_sound (imp h R) s hs
    · exact impSchemas_sound (imp (rule_swap hinv hH hC h) R) s hs
    · cases iff
      · simp at hs
      · simp only [↓reduceIte, List.mem_append] at hs
        rcases hs with hs | hs
        · exact impSchemas_sound (rev h R) s hs
        · exact impSchemas_sound (rev (rule_swap hinv hH hC h) R) s hs
  · simp only [hm, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, or_false] at hs
    rcases hs with hs | hs
    · exact impSchemas_sound (imp h R) s hs
    · cases iff
      · simp at hs
      · simp only [↓reduceIte, List.mem_append, List.not_mem_nil, or_false] at hs
        exact impSchemas_sound (rev h R) s hs

/-- A symmetric property holds on the left iff on the right. -/
theorem rule_symm {m : Nat} (hm : m < T.nProps) (P : SymmetricRingProperty.{0})
    (hP : T.prop m = P) : T.Rule (.atom m false) (.atom m true) true := by
  intro R _ _
  simp only [den, atom_prop hm, sideOf, hP]
  exact SymmetricRingProperty.symmetric_iff R P

/-- On an anti-automorphic ring (property `iA = P_162`) every property's left and right sides
agree (`T_100094`). -/
theorem rule_anti {iA : Nat} (hiA : iA < T.nProps) (hA : T.prop iA = (P_162 : RingProperty))
    {m : Nat} (hm : m < T.nProps) :
    T.Rule (.and (.atom iA false) (.atom m false)) (.atom m true) false := by
  intro R _ _ h
  simp only [den, atom_prop hiA, atom_prop hm, sideOf, hA] at h ⊢
  exact (T_100094 _ h.1).mp h.2

/-- A property whose definition includes commutativity (`P_1`, index `i₁`) implies it, e.g. every
`SymmetricRingProperty.ofCommRingProperty`. -/
theorem rule_comm {m i₁ : Nat} (hm : m < T.nProps) (h₁ : i₁ < T.nProps) (P : RingProperty.{0})
    (hP : T.prop m = P) (hP₁ : T.prop i₁ = (P_1 : RingProperty))
    (hc : ∀ (R : Type) [Ring R], P.left R → IsMulCommutative R) :
    T.Rule (.atom m false) (.atom i₁ false) false := by
  intro R _ _ h
  simp only [den, atom_prop hm, atom_prop h₁, sideOf, hP, hP₁] at h ⊢
  exact hc R h

/-- On an anti-automorphic ring both sides of a literal agree, so `antiMerge` keeps a schema
valid. -/
theorem schemaValid_antiMerge {iA : Nat} (hiA : iA < T.nProps)
    (hA : T.prop iA = (P_162 : RingProperty)) {s : Schema} (hs : T.interp.SchemaValid s) :
    T.interp.SchemaValid (antiMerge iA T.nProps s) := by
  intro n (p : (T.ring n).Param)
  by_cases hc : P_162 ((T.ring n).carrier p)
  · obtain ⟨l, hl, hsat⟩ := hs n p
    refine ⟨_, List.mem_cons_of_mem _ (List.mem_map_of_mem hl), ?_⟩
    by_cases hlp : l.prop < T.nProps
    · simp only [hlp, ↓reduceIte]
      refine Iff.trans ?_ hsat
      change T.interp.sat n p l.prop false ↔ T.interp.sat n p l.prop l.right
      rw [sat_prop hlp, sat_prop hlp]
      cases l.right
      · exact Iff.rfl
      · exact T_100094 _ hc
    · simp only [hlp, ↓reduceIte]
      exact hsat
  · refine ⟨⟨iA, false, false⟩, List.mem_cons_self, iff_of_false ?_ Bool.false_ne_true⟩
    change ¬ T.interp.sat n p iA false
    rw [sat_prop hiA, sideOf, hA]
    exact hc

theorem withAnti_valid {iA : Nat} (hiA : iA < T.nProps) (hA : T.prop iA = (P_162 : RingProperty))
    {ss : List Schema} (h : ∀ s ∈ ss, T.interp.SchemaValid s) :
    ∀ s ∈ withAnti iA T.nProps ss, T.interp.SchemaValid s := by
  intro s hs
  rcases List.mem_append.1 hs with hs | hs
  · exact h s hs
  · obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hs
    exact schemaValid_antiMerge hiA hA (h s' (List.mem_filter.1 hs').1)

/-! ### Links -/

variable (T)

/-- Every member of ring `a` is related (by kind `k`) to some member of ring `b`. -/
def RelHas (k : RelKind) (a b : Nat) : Prop :=
  ∀ p : (T.ring a).Param, ∃ q : (T.ring b).Param,
    RelSem k ((T.ring a).carrier p) ((T.ring b).carrier q)

/-- Every member of ring `b` has some member of ring `a` related to it (by kind `k`). -/
def RelLacks (k : RelKind) (a b : Nat) : Prop :=
  ∀ q : (T.ring b).Param, ∃ p : (T.ring a).Param,
    RelSem k ((T.ring a).carrier p) ((T.ring b).carrier q)

variable {T}

/-- "Has" moves from `b` to `a`. -/
theorem linkValid_has {k : RelKind} {a b : Nat} (h : T.RelHas k a b) :
    T.interp.LinkValid ⟨b, a, k, true⟩ := by
  intro m ⟨hm', hm⟩ r hb (p : (T.ring a).Param)
  obtain ⟨q, hq⟩ := h p
  have hb' : T.interp.sat b q m r := (hb q).2 rfl
  rw [sat_prop hm'] at hb'
  refine iff_of_true ?_ rfl
  change T.interp.sat a p m r
  rw [sat_prop hm']
  exact hq.transfer hm r hb'

/-- "Lacks" moves from `a` to `b`. -/
theorem linkValid_lacks {k : RelKind} {a b : Nat} (h : T.RelLacks k a b) :
    T.interp.LinkValid ⟨a, b, k, false⟩ := by
  intro m ⟨hm', hm⟩ r ha (q : (T.ring b).Param)
  obtain ⟨p, hp⟩ := h q
  refine iff_of_false (fun hq => ?_) Bool.false_ne_true
  change T.interp.sat b q m r at hq
  rw [sat_prop hm'] at hq
  refine Bool.false_ne_true ((ha p).1 ?_)
  change T.interp.sat a p m r
  rw [sat_prop hm']
  exact hp.transfer hm r hq

/-! ### Ring schemas

A ring schema holds at the members of one ring; for a copy of a local value it is `¬ E ∨ ¬ S ∨ S'`
(or `¬ S ∨ S'`), from a proof that `E` and `S` give `S'` at every member. -/

/-- The ring schema `¬ a ∨ b` at ring `n`. -/
theorem ringSchema_imp {n a b : Nat} {ra rb : Bool}
    (h : ∀ p : (T.ring n).Param, T.interp.sat n p a ra → T.interp.sat n p b rb) :
    T.interp.RingSchemaValid n [⟨a, ra, false⟩, ⟨b, rb, true⟩] := by
  intro (p : (T.ring n).Param)
  by_cases ha : T.interp.sat n p a ra
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, iff_of_true (h p ha) rfl⟩
  · exact ⟨_, List.mem_cons_self, iff_of_false ha Bool.false_ne_true⟩

/-- The ring schema `¬ a ∨ ¬ b ∨ c` at ring `n`. -/
theorem ringSchema_imp₂ {n a b c : Nat} {ra rb rc : Bool}
    (h : ∀ p : (T.ring n).Param, T.interp.sat n p a ra → T.interp.sat n p b rb →
      T.interp.sat n p c rc) :
    T.interp.RingSchemaValid n [⟨a, ra, false⟩, ⟨b, rb, false⟩, ⟨c, rc, true⟩] := by
  intro (p : (T.ring n).Param)
  by_cases ha : T.interp.sat n p a ra
  · by_cases hb : T.interp.sat n p b rb
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
        iff_of_true (h p ha hb) rfl⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, iff_of_false hb Bool.false_ne_true⟩
  · exact ⟨_, List.mem_cons_self, iff_of_false ha Bool.false_ne_true⟩

theorem relHas_symm {a b : Nat} (h : T.RelLacks .morita a b) : T.RelHas .morita b a :=
  fun q => (h q).imp fun _ hp => MoritaEqTo.relSem_symm hp

theorem relLacks_symm {a b : Nat} (h : T.RelHas .morita a b) : T.RelLacks .morita b a :=
  fun p => (h p).imp fun _ hq => MoritaEqTo.relSem_symm hq

/-! ### Soundness for real rings

`DartLean.Closure.closure_sound` read through `Tables.interp`: what the closure decides about ring
`n` and atom `m` holds of every member `p` of ring `n`, a ring `(T.ring n).carrier p`. For a
property (`m < T.nProps`) that is `(T.prop m).left`/`.right`; for a value statement, `T.val`; for
a local atom, ring `n`'s local statement. -/

theorem closure_has {inp : Input} (hv : inp.Valid T.interp) (fuel : Nat) {n m : Nat} {r : Bool}
    (h : (closure inp fuel)[(⟨n, m, r⟩ : PropertyFact)]? = some true)
    (p : (T.ring n).Param) : T.interp.sat n p m r :=
  (closure_sound hv fuel _ _ h p).2 rfl

theorem closure_lacks {inp : Input} (hv : inp.Valid T.interp) (fuel : Nat) {n m : Nat} {r : Bool}
    (h : (closure inp fuel)[(⟨n, m, r⟩ : PropertyFact)]? = some false)
    (p : (T.ring n).Param) : ¬ T.interp.sat n p m r :=
  fun hp => Bool.false_ne_true ((closure_sound hv fuel _ _ h p).1 hp)

theorem closure_has_left {inp : Input} (hv : inp.Valid T.interp) (fuel : Nat) {n m : Nat}
    (hm : m < T.nProps) (h : (closure inp fuel)[(⟨n, m, false⟩ : PropertyFact)]? = some true)
    (p : (T.ring n).Param) : (T.prop m).left ((T.ring n).carrier p) := by
  have := closure_has hv fuel h p
  rwa [sat_prop hm] at this

theorem closure_has_right {inp : Input} (hv : inp.Valid T.interp) (fuel : Nat) {n m : Nat}
    (hm : m < T.nProps) (h : (closure inp fuel)[(⟨n, m, true⟩ : PropertyFact)]? = some true)
    (p : (T.ring n).Param) : (T.prop m).right ((T.ring n).carrier p) := by
  have := closure_has hv fuel h p
  rwa [sat_prop hm] at this

theorem closure_lacks_left {inp : Input} (hv : inp.Valid T.interp) (fuel : Nat) {n m : Nat}
    (hm : m < T.nProps) (h : (closure inp fuel)[(⟨n, m, false⟩ : PropertyFact)]? = some false)
    (p : (T.ring n).Param) : ¬ (T.prop m).left ((T.ring n).carrier p) := by
  have := closure_lacks hv fuel h p
  rwa [sat_prop hm] at this

theorem closure_lacks_right {inp : Input} (hv : inp.Valid T.interp) (fuel : Nat) {n m : Nat}
    (hm : m < T.nProps) (h : (closure inp fuel)[(⟨n, m, true⟩ : PropertyFact)]? = some false)
    (p : (T.ring n).Param) : ¬ (T.prop m).right ((T.ring n).carrier p) := by
  have := closure_lacks hv fuel h p
  rwa [sat_prop hm] at this

/-! ### Meta-property refutations

A relation from `a` to `b` of kind `k` (every member of `a` related to one of `b`, or every member
of `b` to one of `a`), with property `m` holding of `b` and failing at `a` on one side, refutes
`k`'s meta-property for `m`: it would move `m` from `b` to `a`. Stated against the closure's
lookups, so that only the lookups are left to evaluate. -/

theorem not_MPsem_of_relHas {inp : Input} (hv : inp.Valid T.interp) (fuel : Nat) {k : RelKind}
    {a b m : Nat} {r : Bool} (h : T.RelHas k a b) (hm : m < T.nProps)
    (hb : (closure inp fuel)[(⟨b, m, r⟩ : PropertyFact)]? = some true)
    (ha : (closure inp fuel)[(⟨a, m, r⟩ : PropertyFact)]? = some false)
    (p : (T.ring a).Param) : ¬ MPsem k (T.prop m) := fun hP => by
  obtain ⟨q, hq⟩ := h p
  have hb' := closure_has hv fuel hb q
  have ha' := closure_lacks hv fuel ha p
  rw [sat_prop hm] at hb' ha'
  exact ha' (hq.transfer hP r hb')

theorem not_MPsem_of_relLacks {inp : Input} (hv : inp.Valid T.interp) (fuel : Nat) {k : RelKind}
    {a b m : Nat} {r : Bool} (h : T.RelLacks k a b) (hm : m < T.nProps)
    (hb : (closure inp fuel)[(⟨b, m, r⟩ : PropertyFact)]? = some true)
    (ha : (closure inp fuel)[(⟨a, m, r⟩ : PropertyFact)]? = some false)
    (q : (T.ring b).Param) : ¬ MPsem k (T.prop m) := fun hP => by
  obtain ⟨p, hp⟩ := h q
  have hb' := closure_has hv fuel hb q
  have ha' := closure_lacks hv fuel ha p
  rw [sat_prop hm] at hb' ha'
  exact ha' (hp.transfer hP r hb')

/-- `MP_15` from an image or polynomial relation over a commutative ring `b` (its `P_1` lookup,
`i₁` being `P_1`'s index). -/
theorem not_MP_15_of_relHas {inp : Input} (hv : inp.Valid T.interp) (fuel : Nat) {k : RelKind}
    {a b m i₁ : Nat} {r : Bool} (h : T.RelHas k a b) (hk : k = .image ∨ k = .polynomial)
    (hm : m < T.nProps) (h₁ : i₁ < T.nProps) (hP₁ : T.prop i₁ = (P_1 : RingProperty))
    (hc : (closure inp fuel)[(⟨b, i₁, false⟩ : PropertyFact)]? = some true)
    (hb : (closure inp fuel)[(⟨b, m, r⟩ : PropertyFact)]? = some true)
    (ha : (closure inp fuel)[(⟨a, m, r⟩ : PropertyFact)]? = some false)
    (p : (T.ring a).Param) : ¬ MP_15.{0} (T.prop m) := by
  obtain ⟨q, hq⟩ := h p
  have hc' := closure_has hv fuel hc q
  have hb' := closure_has hv fuel hb q
  have ha' := closure_lacks hv fuel ha p
  rw [sat_prop h₁, hP₁] at hc'
  rw [sat_prop hm] at hb' ha'
  exact RelSem.not_MP_15 hk hq hc' r hb' ha'

/-- `not_MP_15_of_relHas` for a "lacks" link. -/
theorem not_MP_15_of_relLacks {inp : Input} (hv : inp.Valid T.interp) (fuel : Nat) {k : RelKind}
    {a b m i₁ : Nat} {r : Bool} (h : T.RelLacks k a b) (hk : k = .image ∨ k = .polynomial)
    (hm : m < T.nProps) (h₁ : i₁ < T.nProps) (hP₁ : T.prop i₁ = (P_1 : RingProperty))
    (hc : (closure inp fuel)[(⟨b, i₁, false⟩ : PropertyFact)]? = some true)
    (hb : (closure inp fuel)[(⟨b, m, r⟩ : PropertyFact)]? = some true)
    (ha : (closure inp fuel)[(⟨a, m, r⟩ : PropertyFact)]? = some false)
    (q : (T.ring b).Param) : ¬ MP_15.{0} (T.prop m) := by
  obtain ⟨p, hp⟩ := h q
  have hc' := closure_has hv fuel hc q
  have hb' := closure_has hv fuel hb q
  have ha' := closure_lacks hv fuel ha p
  rw [sat_prop h₁, hP₁] at hc'
  rw [sat_prop hm] at hb' ha'
  exact RelSem.not_MP_15 hk hp hc' r hb' ha'

end Tables

end DartLean.Closure
