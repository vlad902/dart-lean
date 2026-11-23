module

public import Std.Data.HashMap.Basic

@[expose] public section

/-!
# The ring-property closure: data and algorithm

The data and the algorithm behind `scripts/export_results.lean`, independent of any ring or
property. A *property fact* `⟨n, m, right⟩` says that ring `n` has (or, with value `false`, lacks)
atom `m` on the right (`right = true`) or on the left; ring and atom numbers are indices into the
tables of `DartLean.Slop.Closure.Model`. Atoms below the table's `nProps` are ring properties; the
next `nVals` are subset/dimension values that read the same for every ring
(`ringClassicalKrullDim R = 1`); atoms from `nProps + nVals` on are *local*: ring `n`'s own
statements about its members (`Ring.jacobson R_216 = R_216.m`), so the same number means
something different at each ring.

The closure is unit propagation over four kinds of input:

* **units**: known property facts;
* **schemas**: clauses (disjunctions of literals) that hold for every ring, over properties and
  ring-uniform values only;
* **ring schemas**: clauses that hold at one ring, which may mention that ring's local atoms;
* **links**: transfers along ring relations, firing for every property with a proved
  meta-property of the relation's kind (local atoms have none, so links never move them).

`DartLean.Slop.Closure.Sound` proves that every property fact the closure outputs holds.
-/

namespace DartLean.Closure

/-- Ring `ring` has property `prop` on the right (`right = true`) or the left; the value of a
property fact says whether it holds. -/
structure PropertyFact where
  ring : Nat
  prop : Nat
  right : Bool
  deriving DecidableEq, Hashable, Repr

/-- A literal of a schema: "property `prop` holds on side `right`" when `pos`, its negation
otherwise. The ring is left open. -/
structure SLit where
  prop : Nat
  right : Bool
  pos : Bool
  deriving DecidableEq, Repr

/-- A clause holding for every ring: at least one literal holds. -/
abbrev Schema := List SLit

/-- The property fact `l` talks about at ring `n`. -/
def SLit.fact (l : SLit) (n : Nat) : PropertyFact := ⟨n, l.prop, l.right⟩

/-- The kinds of ring relation, one per meta-property that moves properties along it. -/
inductive RelKind where
  | morita | matrix | subring | image | corner | fullCorner | localization | polynomial
  | powerSeries | completion | center
  deriving DecidableEq, Repr

/-- A transfer along a ring relation of kind `kind`: for every property with that kind's
meta-property and either side, a property fact of ring `src` with value `value` gives the same
property fact of ring `dst`. -/
structure Link where
  src : Nat
  dst : Nat
  kind : RelKind
  value : Bool
  deriving Repr

/-- The closure's input. Each list is split into groups, one per source declaration (or per ring
for units and ring schemas), so that its proof of validity can be checked in pieces. A ring schema
`(n, s)` holds at ring `n`. `mps` lists the pairs `(kind, m)` such that property `m` has the
meta-property of `kind`. -/
structure Input where
  nRings : Nat
  units : List (List (PropertyFact × Bool))
  schemas : List (List Schema)
  ringSchemas : List (List (Nat × Schema))
  links : List (List Link)
  mps : List (List (RelKind × Nat))

/-- The closure's state: the value of every property fact decided so far. -/
abbrev State := Std.HashMap PropertyFact Bool

/-! ## Formulas

Ring theorems are stated as formulas and turned into schemas. -/

/-- A propositional formula over the atoms "property `m` holds on side `right`". -/
inductive Fml where
  | atom (m : Nat) (right : Bool)
  | not (f : Fml)
  | and (f g : Fml)
  | or (f g : Fml)
  deriving Repr

/-- The left/right mirror of a formula. -/
def Fml.swap : Fml → Fml
  | .atom m r => .atom m !r
  | .not f => .not f.swap
  | .and f g => .and f.swap g.swap
  | .or f g => .or f.swap g.swap

/-- Every clause `a ++ b` for `a ∈ A`, `b ∈ B`: the conjunctive normal form of a disjunction. -/
def clauseProd (A B : List Schema) : List Schema :=
  A.flatMap fun a => B.map (a ++ ·)

/-- Whether every atom of `f` is below `N`: a rule's formulas mention no local atom. -/
def Fml.atomsBelow (N : Nat) : Fml → Bool
  | .atom m _ => decide (m < N)
  | .not f => f.atomsBelow N
  | .and f g => f.atomsBelow N && g.atomsBelow N
  | .or f g => f.atomsBelow N && g.atomsBelow N

/-- Clauses whose conjunction is `f` (if `pos`) or `¬ f` (otherwise). -/
def Fml.clauses : Bool → Fml → List Schema
  | b, .atom m r => [[⟨m, r, b⟩]]
  | b, .not f => f.clauses !b
  | true, .and f g => f.clauses true ++ g.clauses true
  | false, .and f g => clauseProd (f.clauses false) (g.clauses false)
  | true, .or f g => clauseProd (f.clauses true) (g.clauses true)
  | false, .or f g => f.clauses false ++ g.clauses false

/-- The schemas of the implication `H → C`. -/
def impSchemas (H C : Fml) : List Schema :=
  (Fml.or (.not H) C).clauses true

/-- Whether `f`'s left/right mirror can be taken: atoms numbered `nProps` and above are subset or
dimension values, whose "right" side is the statement about `Rᵐᵒᵖ`; mirroring one stated about
`Rᵐᵒᵖ` reads it about `Rᵐᵒᵖᵐᵒᵖ`, so it needs the value statement (number `m - nProps`) to be one
of `inv`, those known to read the same on `R` and `Rᵐᵒᵖᵐᵒᵖ`. -/
def Fml.swapOK (nProps : Nat) (inv : List Nat) : Fml → Bool
  | .atom m r => m < nProps || !r || inv.contains (m - nProps)
  | .not f => f.swapOK nProps inv
  | .and f g => f.swapOK nProps inv && g.swapOK nProps inv
  | .or f g => f.swapOK nProps inv && g.swapOK nProps inv

/-- The schemas of the rule `H → C` (or `H ↔ C` when `iff`), together with its left/right mirror
when that can be taken. -/
def ruleSchemas (nProps : Nat) (inv : List Nat) (H C : Fml) (iff : Bool) : List Schema :=
  let mirror := H.swapOK nProps inv && C.swapOK nProps inv
  impSchemas H C ++ (if mirror then impSchemas H.swap C.swap else []) ++
    if iff then impSchemas C H ++ (if mirror then impSchemas C.swap H.swap else []) else []

/-- Whether some property occurs in `s` on both sides with the same sign; on an anti-automorphic
ring the two literals are the same, which unit propagation can only use after `antiMerge`. -/
def needsMerge (s : Schema) : Bool :=
  s.any fun l => s.any fun l' => l.prop == l'.prop && l.pos == l'.pos && l.right != l'.right

/-- `s` with every property literal (number below `nProps`) moved to the left, or the ring isn't
anti-automorphic (property `iA`, `P_162`, fails). -/
def antiMerge (iA nProps : Nat) (s : Schema) : Schema :=
  ⟨iA, false, false⟩ :: s.map fun l => if l.prop < nProps then { l with right := false } else l

/-- `ss` together with the `antiMerge` of each schema that needs it. -/
def withAnti (iA nProps : Nat) (ss : List Schema) : List Schema :=
  ss ++ (ss.filter needsMerge).map (antiMerge iA nProps)

/-! ## The algorithm -/

/-- The value of literal `l` at ring `n`, if its property fact is decided. -/
def litVal (st : State) (n : Nat) (l : SLit) : Option Bool :=
  st[l.fact n]?.map (· == l.pos)

/-- Unit propagation of schema `s` at ring `n`: if every literal but one (up to repeats) is false
and that one is undecided, it must hold. -/
def stepSchema (st : State) (n : Nat) (s : Schema) : State :=
  match (s.filter (fun l => litVal st n l != some false)).eraseDups with
  | [u] => if litVal st n u = none then st.insert (u.fact n) u.pos else st
  | _ => st

/-- Fires link `lk` for property `m` on side `r`. -/
def stepLinkAt (st : State) (lk : Link) (m : Nat) (r : Bool) : State :=
  if st[(⟨lk.src, m, r⟩ : PropertyFact)]? = some lk.value ∧
      st[(⟨lk.dst, m, r⟩ : PropertyFact)]? = none then
    st.insert ⟨lk.dst, m, r⟩ lk.value
  else st

/-- Fires link `lk` for every property with its kind's meta-property, on both sides. -/
def stepLink (mps : List (RelKind × Nat)) (st : State) (lk : Link) : State :=
  mps.foldl (fun st km =>
    if km.1 = lk.kind then stepLinkAt (stepLinkAt st lk km.2 false) lk km.2 true else st) st

/-- One pass: every link, then every schema at every ring, then every ring schema at its ring. -/
def pass (inp : Input) (st : State) : State :=
  let mps := inp.mps.flatten
  let st := inp.links.foldl (fun st g => g.foldl (stepLink mps) st) st
  let st := (List.range inp.nRings).foldl (fun st n =>
    inp.schemas.foldl (fun st g => g.foldl (fun st s => stepSchema st n s) st) st) st
  inp.ringSchemas.foldl (fun st g => g.foldl (fun st x => stepSchema st x.1 x.2) st) st

/-- The units, keeping the first value given for a property fact. -/
def initState (inp : Input) : State :=
  inp.units.foldl (fun st g =>
    g.foldl (fun st u => if st.contains u.1 then st else st.insert u.1 u.2) st) {}

/-- Passes until nothing changes, or `fuel` runs out. -/
def loop (inp : Input) : Nat → State → State
  | 0, st => st
  | k + 1, st =>
    let st' := pass inp st
    if st'.size = st.size then st' else loop inp k st'

/-- The closure of `inp`, with at most `fuel` passes. -/
def closure (inp : Input) (fuel : Nat) : State :=
  loop inp fuel (initState inp)

end DartLean.Closure
