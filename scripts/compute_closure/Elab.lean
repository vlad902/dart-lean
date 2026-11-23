import Lean
import DartLean.Attributes
import DartLean.Slop.Closure.Clause
import compute_closure.Trace

/-!
# Building the closure's input and its validity proof

Reads the `@[dart_*]` declarations of an environment that imports `DartLean`, and adds:

* `DartClosure.tables`: the rings, properties and value statements, as binary trees
  (`DartLean.Closure.Tables`);
* `DartClosure.input`: the closure's input (`DartLean.Closure.Input`);
* `DartClosure.sound`: every property fact of `closure DartClosure.input fuel` holds,
  an instance of `DartLean.Closure.closure_sound`.

*Value statements* are the subset/dimension values the theorems and `@[dart_ring_fact]`s mention
(`ringClassicalKrullDim R = 1`, `Ring.jacobson R = ⊥`), each a closed `fun R [Ring R] => …`. A fact
whose value doesn't mention the ring and matches none gets its own, from a statement with the same
head or `dimLhsTemplates` (`plainTemplates`); so does a theorem's statement about `Rᵐᵒᵖ`, read on
the right, so that one statement never gets two atoms. Besides the theorems, they get rules telling two values of one subset or
dimension apart (`exclusionTactic`), copying values across a theorem's equation between two
subsets or dimensions (`copyTactic`), and moving a value between the two sides: a side-free
subset's (`sideFreeSubsets`), and a dimension's (DART's symmetric dimensions, and any dimension on
an anti-automorphic ring, `P_162`: `opEqTerms`; the same lemmas show a dimension reads the same on
`R` and `Rᵐᵒᵖᵐᵒᵖ`, so a rule with a dimension on the right gets its mirror too). Every property's two sides agree on an
anti-automorphic ring too (`rule_anti`); commutative rings are covered through the tagged
`T_497` and `T_496` (commutative ⟹ involutive ⟹ anti-automorphic). A property whose definition
includes commutativity implies `P_1` (`commTactic`, `rule_comm`). Those proofs come from tactics
run here; a rule whose tactic fails is just left out. Values that depend on a family's parameter
(`↑prm.n`) stay out of the closure: a value statement is about every ring.

Every proof is checked by the kernel as it is added (`tryThm`), and `DartClosure.sound` may use no
axiom beyond `propext`, `Classical.choice` and `Quot.sound`. The kernel also checks that each
index of the tables holds the ring, property or value statement the output names for it, and each
value statement's label is checked against its shape (see "Labels" below). A declaration whose proof the kernel rejects
is skipped and reported, which can only remove property facts from the output. Proofs are grouped
one theorem per ring (units), per declaration (rules, relations) and per relation kind
(meta-properties): checking one proof of everything is several times slower.

The theory (`DartLean.Slop.Closure.Model`, `Sound`) is referred to by name: it is only loaded at
run time, with the rest of `DartLean`.
-/

open Lean Meta DartLean DartLean.Closure

namespace ComputeClosure

/-- A constant of the closure's theory, from `DartLean.Closure`. -/
private def thy (s : String) (us : List Level := []) : Expr :=
  mkConst (s!"DartLean.Closure.{s}").toName us

/-- `c` with every universe parameter set to `0`. -/
def instZero (c : Name) : MetaM Expr := do
  let ci ← getConstInfo c
  return mkConst c (ci.levelParams.map fun _ => Level.zero)

/-- A declaration left out of the closure, and why. `byDesign` marks theorems the closure doesn't
cover (subset/dimension atoms, unsupported relation types); the rest are kernel rejections. -/
structure Skip where
  decl : String
  reason : String
  byDesign : Bool

/-! ### Terms -/

/-- The last component of `n`, e.g. `R_12` for `DartLean.R_12`. -/
def lastStr (n : Name) : String :=
  match n with
  | .str _ s => s
  | _ => n.toString

def natE (n : Nat) : Expr := toExpr n
def boolE (b : Bool) : Expr := toExpr b

def tablesE : Expr := mkConst `DartClosure.tables
def interpE : Expr := mkApp (thy "Tables.interp") tablesE
def ringE (n : Nat) : Expr := mkApp2 (thy "Tables.ring") tablesE (natE n)
def propE (m : Nat) : Expr := mkApp2 (thy "Tables.prop") tablesE (natE m)
def paramE (n : Nat) : Expr := mkApp (thy "RingEntry.Param") (ringE n)
def carrierE (n : Nat) (p : Expr) : Expr := mkApp2 (thy "RingEntry.carrier") (ringE n) p
def ringInstE (n : Nat) (p : Expr) : Expr := mkApp2 (thy "RingEntry.ring") (ringE n) p

def pfE (n m : Nat) (r : Bool) : Expr :=
  mkApp3 (mkConst ``PropertyFact.mk) (natE n) (natE m) (boolE r)

def relKindE : RelKind → Expr
  | .morita => mkConst ``RelKind.morita
  | .matrix => mkConst ``RelKind.matrix
  | .subring => mkConst ``RelKind.subring
  | .image => mkConst ``RelKind.image
  | .corner => mkConst ``RelKind.corner
  | .fullCorner => mkConst ``RelKind.fullCorner
  | .localization => mkConst ``RelKind.localization
  | .polynomial => mkConst ``RelKind.polynomial
  | .powerSeries => mkConst ``RelKind.powerSeries
  | .completion => mkConst ``RelKind.completion
  | .center => mkConst ``RelKind.center

def linkE (src dst : Nat) (k : RelKind) (v : Bool) : Expr :=
  mkApp4 (mkConst ``Link.mk) (natE src) (natE dst) (relKindE k) (boolE v)

def mkProdE (α β a b : Expr) : Expr := mkApp4 (mkConst ``Prod.mk [0, 0]) α β a b

/-- `x ∈ l` for `l : List α`. -/
def memE (α l x : Expr) : Expr :=
  mkApp5 (mkConst ``Membership.mem [0, 0]) α (mkApp (mkConst ``List [0]) α)
    (mkApp (mkConst ``List.instMembership [0]) α) l x

/-- `∀ x ∈ l, P x`. -/
def memStmt (α P l : Expr) : Expr :=
  .forallE `x α (.forallE `h (memE α (l.liftLooseBVars 0 1) (.bvar 0))
    (mkApp P (.bvar 1)).headBeta .default) .default

/-- The list of the `x`s and a proof of `∀ x ∈ [x, …], P x` from proofs of each `P x`. -/
def mkForallMem (α P : Expr) : List (Expr × Expr) → Expr × Expr
  | [] => (mkApp (mkConst ``List.nil [0]) α, mkApp2 (mkConst ``List.forall_mem_nil [0]) α P)
  | (x, px) :: rest =>
    let (l, pl) := mkForallMem α P rest
    let l' := mkApp3 (mkConst ``List.cons [0]) α x l
    let px' := (mkApp P x).headBeta
    let iff := mkApp4 (mkConst ``List.forall_mem_cons [0]) α P x l
    (l', mkApp4 (mkConst ``Iff.mpr) (memStmt α P l') (mkAnd px' (memStmt α P l)) iff
      (mkApp4 (mkConst ``And.intro) px' (memStmt α P l) px pl))

/-! ### Adding checked declarations -/

/-- Adds `name : type := value` as a theorem; the kernel's error, if it rejects it.

Fails unless `Elab.async` is off: with it on, `addDecl` returns before the kernel has checked the
declaration and a rejection would go unnoticed. As a second guard, an accepted theorem must be in
the kernel's environment (`Environment.checked`). -/
def tryThm (name : Name) (type value : Expr) : CoreM (Option String) := do
  if Elab.async.get (← getOptions) then
    throwError "tryThm needs `Elab.async` off, so that `addDecl` reports kernel errors"
  try
    addDecl (.thmDecl { name, levelParams := [], type, value, all := [name] })
  catch e => return some (← e.toMessageData.toString)
  unless ((← getEnv).checked.get.find? name).isSome do
    throwError "{name} was added, but it is not in the kernel-checked environment"
  return none

/-- The axioms a kernel-checked declaration of the closure may use. -/
def stdAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The axioms outside `stdAxioms` that the constant `c` uses. -/
def badAxioms (c : Name) : CoreM (Array Name) :=
  return (← collectAxioms c).filter (!stdAxioms.contains ·)

/-- Adds the theorem `name : ∀ x ∈ [xs], P x` for the items whose proof the kernel accepts,
returning the list and the theorem. Items whose proof is rejected are skipped; a batch is first
tried whole, and only split up if that fails. -/
def checkedGroup (name : Name) (α P : Expr) (items : Array (Expr × Expr × String))
    (skips : IO.Ref (Array Skip)) : CoreM (Expr × Expr) := do
  let (l, pf) := mkForallMem α P (items.toList.map fun (x, px, _) => (x, px))
  if (← tryThm name (memStmt α P l) pf).isNone then return (l, mkConst name)
  let mut ok := #[]
  for h : i in [0:items.size] do
    let (x, px, label) := items[i]
    match ← tryThm (name.appendIndexAfter i) (mkApp P x).headBeta px with
    | none => ok := ok.push (x, px)
    | some err => skips.modify (·.push ⟨label, err, false⟩)
  let (l, pf) := mkForallMem α P ok.toList
  if let some err ← tryThm name (memStmt α P l) pf then
    throwError "group {name} rejected after dropping bad items: {err}"
  return (l, mkConst name)

/-! ### Tables -/

/-- The type standing for the ring `e`: `e` itself if it is a type, otherwise its coercion. -/
def ringCarrier (e : Expr) : MetaM Expr := do
  if (← whnfR (← inferType e)).isSort then return e
  let some t ← coerceToSort? e | throwError "{e} is neither a type nor coercible to one"
  return t

/-- `R_n.Param.{0}` and its universe. -/
def paramOf (ring : Name) : MetaM (Expr × Level) := do
  let P ← instZero (ring ++ `Param)
  let .sort l ← whnf (← inferType P) | throwError "{ring}.Param is not a type"
  return (P, l.dec.getD Level.zero)

/-- `RingEntry` for the ring `r` at universe 0, the carrier given as a function of the parameter. -/
def ringEntry (r : DartRingEntry) : MetaM Expr := do
  let c ← instZero r.name
  let (U, body) ← if r.family then do
      let (P, s) ← paramOf r.name
      pure (mkApp (mkConst ``ULift [1, s]) P,
        fun p => mkApp c (mkApp2 (mkConst ``ULift.down [1, s]) P p))
    else pure (mkConst ``PUnit [2], fun _ => c)
  withLocalDeclD `p U fun p => do
    let car ← ringCarrier (body p)
    let ring ← synthInstance (← mkAppM `Ring #[car])
    let nt ← synthInstance (← mkAppM `Nontrivial #[car])
    return mkAppN (thy "RingEntry.mk") #[U, ← mkLambdaFVars #[p] car, ← mkLambdaFVars #[p] ring,
      ← mkLambdaFVars #[p] nt]

/-- Property `name` as a `RingProperty.{0}`, as the tables hold it. -/
def propAsRP (name : Name) : MetaM Expr := do
  let c ← instZero name
  let ty ← whnfR (← inferType c)
  return if ty.isAppOf `DartLean.SymmetricRingProperty then
    mkApp (mkConst `DartLean.SymmetricRingProperty.toRingProperty [0]) c else c

/-- The tree holding `xs[c - 1]` at code `c` (see `DartLean.Closure.BTree`). -/
partial def buildTree (α : Expr) (u : Level) (xs : Array Expr) (d acc : Nat) : Expr :=
  let c := 2 ^ d + acc
  if c > xs.size then mkApp (thy "BTree.leaf" [u]) α
  else mkApp4 (thy "BTree.node" [u]) α (buildTree α u xs (d + 1) acc) xs[c - 1]!
    (buildTree α u xs (d + 1) (acc + 2 ^ d))

/-! ### Rule statements -/

/-- The property `e` stands for, through a `SymmetricRingProperty` coercion if any. -/
def propIndex (propIdx : NameMap Nat) (e : Expr) : Except String Nat := do
  let e := if e.isAppOfArity `DartLean.SymmetricRingProperty.toRingProperty 1 then e.appArg! else e
  let .const n _ := e | throw s!"atom about a property that isn't a constant: {e}"
  let some m := propIdx.find? n | throw s!"atom about {n}, which isn't a `@[dart_property]`"
  return m

/-- `e`, a statement about the ring `R`, as a `Fml`. A subset/dimension value statement is atom
`nProps + k` for the value statement `k` that `val` finds or registers for it. -/
partial def parseFml (propIdx : NameMap Nat) (nProps : Nat)
    (val : Expr → MetaM (Option (Nat × Bool))) (R : Expr) (e : Expr) :
    MetaM (Except String Expr) := do
  let e ← instantiateMVars e
  let rec go (e : Expr) : ExceptT String MetaM Expr := do
    if e.isAppOfArity ``And 2 then
      return mkApp2 (mkConst ``Fml.and) (← go e.appFn!.appArg!) (← go e.appArg!)
    if e.isAppOfArity ``Or 2 then
      return mkApp2 (mkConst ``Fml.or) (← go e.appFn!.appArg!) (← go e.appArg!)
    if e.isAppOfArity ``Not 1 then
      return mkApp (mkConst ``Fml.not) (← go e.appArg!)
    if e.isAppOfArity ``Ne 3 then
      return mkApp (mkConst ``Fml.not) (← go (← mkEq e.appFn!.appArg! e.appArg!))
    let atom (P R' : Expr) (right : Bool) : ExceptT String MetaM Expr := do
      unless R' == R do throwThe String s!"atom not about the theorem's ring: {e}"
      let m ← match propIndex propIdx P with
        | .ok m => pure m
        | .error err => throwThe String err
      return mkApp2 (mkConst ``Fml.atom) (natE m) (boolE right)
    if e.isAppOfArity `DartLean.RingProperty.left 3 then
      return ← atom e.appFn!.appFn!.appArg! e.appFn!.appArg! false
    if e.isAppOfArity `DartLean.RingProperty.right 3 then
      return ← atom e.appFn!.appFn!.appArg! e.appFn!.appArg! true
    if e.isAppOfArity `DFunLike.coe 7 && (e.getArg! 0).isConstOf `DartLean.SymmetricRingProperty then
      return ← atom (e.getArg! 4) (e.getArg! 5) false
    if let some (k, r) ← (val e : MetaM _) then
      return mkApp2 (mkConst ``Fml.atom) (natE (nProps + k)) (boolE r)
    throwThe String s!"not a ring-property or subset/dimension statement: {← ppExpr e}"
  go e |>.run

/-- The rule proved by the ring theorem `T`: its hypothesis, conclusion, whether it is an `↔`, and
its proof as a `Tables.Rule`. -/
def parseTheorem (propIdx : NameMap Nat) (nProps : Nat)
    (val : Expr → Expr → Expr → MetaM (Option (Nat × Bool))) (T : Name) :
    MetaM (Except String (Expr × Expr × Bool × Expr)) := do
  let Tc ← instZero T
  withLocalDeclD `R (mkSort Level.one) fun R => do
  withLocalDecl `inst .instImplicit (mkApp (mkConst `Ring [0]) R) fun inst => do
  withLocalDecl `nt .instImplicit (mkApp (mkConst `Nontrivial [0]) R) fun nt => do
    let ty ← instantiateForall (← inferType Tc) #[R, inst]
    let (ty, args) ←
      match ty with
      | .forallE _ dom body _ =>
        if dom.isAppOfArity `Nontrivial 1 then pure (body.instantiate1 nt, #[R, inst, nt])
        else pure (ty, #[R, inst])
      | _ => pure (ty, #[R, inst])
    let (H, C, iff) ←
      if ty.isAppOfArity ``Iff 2 then pure (ty.appFn!.appArg!, ty.appArg!, true)
      else if ty.isArrow then pure (ty.bindingDomain!, ty.bindingBody!, false)
      else return .error s!"not an implication or equivalence: {← ppExpr ty}"
    match ← parseFml propIdx nProps (val R inst) R H, ← parseFml propIdx nProps (val R inst) R C with
    | .ok H', .ok C' => return .ok (H', C', iff, ← mkLambdaFVars #[R, inst, nt] (mkAppN Tc args))
    | .error err, _ | _, .error err => return .error err

/-! ### Subset and dimension values -/

/-- A value statement of the closure's tables, `fun (R : Type) [Ring R] => head R = v` (or
`= head' R`, an equation between two heads). -/
structure ValPred where
  pred : Expr
  head : Name
  /-- `pred` is about `Rᵐᵒᵖ` (read on the left), because no statement about `R` matched it or
  could be built for it. -/
  aboutOp : Bool
  /-- An equation between two heads. -/
  isEq : Bool
  /-- The value, pretty-printed. -/
  value : String
  deriving Inhabited

/-- Every constant a `@[dart_ring_fact]` statement may apply to the ring. -/
def specHeads : List Name := dartFactSpecs.flatMap (·.heads)

/-- The first `dartFactSpecs` head applied in `e`. -/
def findHead? (e : Expr) : Option Name :=
  (e.find? fun s => s.isApp && match s.getAppFn with
    | .const n _ => specHeads.contains n
    | _ => false).map (·.getAppFn.constName!)

/-- The head of `e` if it states a subset/dimension value, `head … = v`. -/
def valueHead? (e : Expr) : Option Name :=
  if e.isAppOfArity ``Eq 3 then findHead? (e.getArg! 1) else none

/-- Whether `e` mentions `Rᵐᵒᵖ`. -/
def mentionsOp (R e : Expr) : Bool :=
  (e.find? fun s => s.isAppOfArity `MulOpposite 1 && s.appArg! == R).isSome

/-- Whether the value statement `e` is an equation between two heads. -/
def isHeadEq (e : Expr) : Bool :=
  e.isAppOfArity ``Eq 3 && (findHead? (e.getArg! 2)).isSome

/-- `Rᵐᵒᵖ` and its ring instance. -/
def ringOp (R : Expr) : MetaM (Expr × Expr) := do
  let Rop := mkApp (mkConst `MulOpposite [0]) R
  return (Rop, ← synthInstance (mkApp (mkConst `Ring [0]) Rop))

/-- Value statements of the tables, registered as the theorems and facts are read. -/
abbrev Registry := IO.Ref (Array ValPred)

/-- Registers `fun R inst => e`. -/
def register (reg : Registry) (R inst e : Expr) (aboutOp : Bool) : MetaM Nat := do
  let rhs := e.getArg! 2
  let pred ← mkLambdaFVars #[R, inst] e
  let value := toString (← ppExpr rhs)
  let v : ValPred := ⟨pred, (valueHead? e).get!, aboutOp, isHeadEq e, value⟩
  let vs ← reg.get
  reg.set (vs.push v)
  return vs.size

/-- `fun R inst => lhs R = v` from a value statement `fun R inst => lhs R = _`, if `v` has the
type of `lhs R` for every ring `R`. -/
def withValue (template v : Expr) : MetaM (Option Expr) :=
  lambdaTelescope template fun xs body => do
    unless ← isDefEq (← inferType v) (body.getArg! 0) do return none
    return some (← mkLambdaFVars xs (mkApp3 body.getAppFn (body.getArg! 0) (body.getArg! 1) v))

/-- `fun R inst => lhs R`, the left side of a value statement. -/
def lhsOf (pred : Expr) : MetaM Expr :=
  lambdaTelescope pred fun xs body => mkLambdaFVars xs (body.getArg! 1)

/-- The left side of each dimension's statement, `fun (R : Type) [Ring R] => f R`, for facts no
theorem has a statement to match against: `DartFactSpec.lhsTemplate`. -/
def dimLhsTemplates : List (Name × String) :=
  dartFactSpecs.filterMap fun s =>
    if s.isDimension && !s.op then s.lhsTemplate.map (s.heads.head!, ·) else none

/-- Elaborates the term `t`, with no metavariables left. -/
def elabClosed (t : String) : MetaM (Option Expr) := do
  let .ok stx := Parser.runParserCategory (← getEnv) `term t | return none
  let withMap (ctx : Core.Context) : Core.Context :=
    { ctx with fileName := "<term>", fileMap := FileMap.ofString t }
  withTheReader Core.Context withMap do
  try
    let e ← Elab.Term.TermElabM.run' do
      let e ← Elab.Term.elabTerm stx none
      Elab.Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    if e.hasMVar then return none
    return some e
  catch _ => return none

/-- `fun R inst => lhs R = v` from a left side `fun R inst => lhs R`, if the types fit. -/
def eqOfLhs (lhs v : Expr) : MetaM (Option Expr) :=
  lambdaTelescope lhs fun xs l => do
    unless ← isDefEq (← inferType v) (← inferType l) do return none
    return some (← mkLambdaFVars xs (← mkEq l v))

/-- Statements `fun R inst => head R = v` built from a registered statement with the same head
(its left side) or the head's `dimLhsTemplates` entry. -/
def plainTemplates (vs : Array ValPred) (head : Name) (rhs : Expr) : MetaM (Array Expr) := do
  let mut preds := #[]
  for q in vs do
    if q.head == head && !q.aboutOp then
      if let some p ← withValue q.pred rhs then preds := preds.push p
  if let some (_, t) := dimLhsTemplates.find? (·.1 == head) then
    if let some lhs ← elabClosed t then
      if let some p ← eqOfLhs lhs rhs then preds := preds.push p
  return preds

/-- The value statement `e` about the ring `R` (with instance `inst`) is, and on which side: a
statement about `Rᵐᵒᵖ` is read on the right of one about `R` when one matches. An equation between
two heads is about `Rᵐᵒᵖ` only if both sides are: `MulOpposite.op ⁻¹' (f Rᵐᵒᵖ) = g R` is a
right-side subset seen in `R`, an equation about `R`. Registers `e` if it is new and `add` (`addOp` for one about `Rᵐᵒᵖ`, as the right side of a new
statement about `R` when `plainTemplates` gives one). -/
def lookupVal (reg : Registry) (add addOp : Bool) (R inst e : Expr) :
    MetaM (Option (Nat × Bool)) := do
  let some head := valueHead? e | return none
  let vs ← reg.get
  let isEq := isHeadEq e
  let isOp := if isEq then mentionsOp R (e.getArg! 1) && mentionsOp R (e.getArg! 2)
    else mentionsOp R e
  let lam ← mkLambdaFVars #[R, inst] e
  if isOp then
    let (Rop, instOp) ← ringOp R
    for h : i in [0:vs.size] do
      if vs[i].head == head && !vs[i].aboutOp && vs[i].isEq == isEq then
        if ← isDefEq (vs[i].pred.beta #[Rop, instOp]) e then return some (i, true)
    for h : i in [0:vs.size] do
      if vs[i].head == head && vs[i].aboutOp && vs[i].isEq == isEq then
        if ← isDefEq vs[i].pred lam then return some (i, false)
    unless addOp do return none
    -- prefer a statement about `R`, read on the right: one atom per statement, whichever of the
    -- two forms (`head Rᵐᵒᵖ = v` or `head R = v`) is met first
    if !isEq && !(e.getArg! 2).hasFVar then
      for pred in ← plainTemplates vs head (e.getArg! 2) do
        if ← isDefEq (pred.beta #[Rop, instOp]) e then
          reg.set (vs.push ⟨pred, head, false, false, toString (← ppExpr (e.getArg! 2))⟩)
          return some (vs.size, true)
    return some (← register reg R inst e true, false)
  for h : i in [0:vs.size] do
    if vs[i].head == head && !vs[i].aboutOp && vs[i].isEq == isEq then
      if ← isDefEq vs[i].pred lam then return some (i, false)
  unless add do return none
  return some (← register reg R inst e false, false)

/-- The value statement for the fact `e` about the carrier `car` (instance `instC`), stated about
`carᵐᵒᵖ` if `op`, and on which side. A fact with a value that doesn't mention the ring and matches
no statement gets a new one, made from a statement with the same head. -/
def lookupFact (reg : Registry) (car instC e : Expr) (op : Bool) : MetaM (Option (Nat × Bool)) := do
  let some head := valueHead? e | return none
  let vs ← reg.get
  let (cop, instOp) ← ringOp car
  for h : i in [0:vs.size] do
    let q := vs[i]
    if q.head != head || q.isEq then continue
    if !q.aboutOp then
      if ← isDefEq (q.pred.beta (if op then #[cop, instOp] else #[car, instC])) e then
        return some (i, op)
    else if op then
      if ← isDefEq (q.pred.beta #[car, instC]) e then return some (i, false)
  let rhs := e.getArg! 2
  if rhs.hasFVar || (rhs.find? fun s => s == car).isSome then return none
  for pred in ← plainTemplates vs head rhs do
    unless ← isDefEq (pred.beta (if op then #[cop, instOp] else #[car, instC])) e do continue
    let value := toString (← ppExpr rhs)
    reg.set (vs.push ⟨pred, head, false, false, value⟩)
    return some (vs.size, op)
  return none

/-- Runs the tactic `tac` on `goal`; its proof, if it closes the goal. -/
def proveByTactic (goal : Expr) (tac : String) : MetaM (Option Expr) := do
  let stx ← match Parser.runParserCategory (← getEnv) `tactic tac with
    | .ok stx => pure stx
    | .error err => throwError "can't parse the tactic {tac}: {err}"
  let mvar ← mkFreshExprMVar goal
  -- the syntax's positions are into `tac`, so messages need `tac`'s file map
  let withMap (ctx : Core.Context) : Core.Context :=
    { ctx with fileName := "<tactic>", fileMap := FileMap.ofString tac }
  withTheReader Core.Context withMap do
  try
    let gs ← Elab.Term.TermElabM.run' (Elab.Tactic.run mvar.mvarId! (Elab.Tactic.evalTactic stx))
    unless gs.isEmpty do return none
    let pf ← instantiateMVars mvar
    if pf.hasMVar || pf.hasSorry then return none
    return some pf
  catch e =>
    if (← IO.getEnv "CLOSURE_DEBUG").isSome then
      IO.eprintln s!"  tactic failed on {← ppExpr goal}: {← e.toMessageData.toString}"
    return none

/-- How two different values of one subset/dimension are told apart. -/
def exclusionTactic : String :=
  "(intro R _ _ h₁ h₂; rw [h₁] at h₂; first | exact absurd h₂ (by decide) | simp at h₂ | \
    exact absurd h₂ bot_ne_top | exact absurd h₂ top_ne_bot | norm_num at h₂)"

/-- `P.left R → IsMulCommutative R` for a property whose definition includes commutativity:
`ofCommRingProperty` (`∃ _ : IsMulCommutative R, …`), `∃ _ : IsField R, …`, or `IsField R`. -/
def commTactic : String :=
  "(intro R _ h; first | exact h.1 | exact ⟨⟨h.1.mul_comm⟩⟩ | exact ⟨⟨h.mul_comm⟩⟩)"

/-- Closes a goal that two sets (or subsets) are equal by computation, e.g. `op ⁻¹' ↑⊥ = ↑⊥`. -/
def setEqCloser : String := "first | rfl | (simp; done) | (ext; simp; done) | (simp; ext; simp; done)"

/-- `copyTactic`'s steps once `hE` and `hq` are in scope. -/
def copyBody (toLeft onOp : Bool) : String :=
  let er := if toLeft then "hE" else "← hE"
  let pre := if onOp then "← (Set.preimage_injective.mpr MulOpposite.op_surjective).eq_iff, " else ""
  s!"first | (rw [{pre}{er}, hq] <;> {setEqCloser}) | \
    (rw [← SetLike.coe_set_eq, {pre}{er}, hq] <;> {setEqCloser})"

/-- How a value of one side of an equation `hE : f R = g R` between two subsets or dimensions
(`hq : f R = v`) gives one of the other (`g R = w`, the goal): `toLeft` when the goal is about `f`.
A goal about the right-side subset `f Rᵐᵒᵖ` (`onOp`, `f R` being `op ⁻¹' f Rᵐᵒᵖ`) is first moved
into `R` along `op ⁻¹'`. -/
def copyTactic (toLeft onOp : Bool) : String :=
  "(intro R _ _ h; obtain ⟨hE, hq⟩ := h; " ++ copyBody toLeft onOp ++ ")"

/-- For each dimension, terms proving `f Rᵐᵒᵖ = f R`: for every ring (DART's symmetric
dimensions), and for an anti-automorphic ring (the others, through an anti-automorphism
`φ : R ≃+* Rᵐᵒᵖ`, in scope in the tactic). The first that elaborates is used. -/
def opEqTerms : List (Name × List String × List String) :=
  let viaIso (lem : String) := s!"({lem} φ).symm"
  [(`DartLean.ringClassicalKrullDim, ["DartLean.ringClassicalKrullDim_op R"], []),
   (`Cardinal.mk, ["Cardinal.mk_congr MulOpposite.opEquiv.symm"], []),
   (`DartLean.weakGlobalDim, ["DartLean.weakGlobalDim_op_eq_weakGlobalDim R",
      "DartLean.WeakGlobalDimSymm.weakGlobalDim_op_eq_weakGlobalDim R"], []),
   (`globalDimension, [], [viaIso "DartLean.globalDimension_eq_of_ringEquiv",
      viaIso "globalDimension_eq_of_ringEquiv"]),
   (`Module.length, [], [viaIso "DartLean.length_eq_of_ringEquiv"]),
   (`DartLean.udim, [], [viaIso "DartLean.udim_ringEquiv"]),
   (`DartLean.loewyLengthLeft, [], [viaIso "DartLean.loewyLengthLeft_ringEquiv"])]

/-- The subsets DART records with one id and no side, as they are the same set for `R` and `Rᵐᵒᵖ`:
for each, `op ⁻¹' f Rᵐᵒᵖ = f R` (with `R` in scope) and a proof. Their value on `Rᵐᵒᵖ` (which a
rule's mirror concludes) is their value on `R`. The maximal ideal (`SUBSET_10`) is side-free too
but left out: its heads (`IsLocalRing.maximalIdeal`, `IsLocalRing.nonunitsIdeal`) take an
`IsLocalRing` instance, which a statement about every ring can't supply. -/
def sideFreeSubsets : List (Name × String × String) :=
  let opEq (f : String) (coe : Bool) :=
    if coe then s!"MulOpposite.op ⁻¹' ({f} Rᵐᵒᵖ : Set Rᵐᵒᵖ) = ({f} R : Set R)"
    else s!"MulOpposite.op ⁻¹' {f} Rᵐᵒᵖ = {f} R"
  [(`Ring.jacobson, opEq "Ring.jacobson" true,
      "Set.ext fun _ => TauCeti.Ring.op_mem_jacobson_mulOpposite_iff"),
   (`DartLean.units, opEq "DartLean.units" false, "Set.ext fun _ => isUnit_op"),
   (`DartLean.nilpotents, opEq "DartLean.nilpotents" false, "Set.ext fun _ => isNilpotent_op"),
   (`DartLean.primeRadical, opEq "DartLean.primeRadical" true,
      "Set.ext fun _ => DartLean.op_mem_primeRadical_op_iff"),
   (`DartLean.idempotents, opEq "DartLean.idempotents" false,
      "Set.ext fun x => show IsIdempotentElem (MulOpposite.op x) ↔ IsIdempotentElem x by \
        simp only [IsIdempotentElem, ← MulOpposite.op_mul, MulOpposite.op_inj]"),
   (`DartLean.zeroDivisors, opEq "DartLean.zeroDivisors" false,
      "Set.ext fun x => show MulOpposite.op x ∉ nonZeroDivisors Rᵐᵒᵖ ↔ x ∉ nonZeroDivisors R \
        from not_congr (by simp only [mem_nonZeroDivisors_iff]; constructor <;> \
        rintro ⟨h1, h2⟩ <;> refine ⟨fun a ha => ?_, fun a ha => ?_⟩ <;> first \
        | exact MulOpposite.op_injective (h2 (MulOpposite.op a) \
            (MulOpposite.unop_injective (by simpa using ha))) \
        | exact MulOpposite.op_injective (h1 (MulOpposite.op a) \
            (MulOpposite.unop_injective (by simpa using ha))) \
        | exact MulOpposite.unop_injective (h2 (MulOpposite.unop a) \
            (MulOpposite.op_injective (by simpa using ha))) \
        | exact MulOpposite.unop_injective (h1 (MulOpposite.unop a) \
            (MulOpposite.op_injective (by simpa using ha))))")]

/-- An `opEqTerms` symmetry term `t : f Rᵐᵒᵖ = f R`, stated about `Rᵐᵒᵖ` instead (`f Rᵐᵒᵖᵐᵒᵖ =
f Rᵐᵒᵖ`): its trailing argument `R`, if any, becomes `Rᵐᵒᵖ`. -/
def opOfR (t : String) : String := if t.endsWith " R" then t ++ "ᵐᵒᵖ" else t

/-- `first | t₁ | t₂ | …` over `exact` of each term after `pre`. -/
def firstExact (pre : String) (terms : List String) (wrap : String → String) : String :=
  "(" ++ pre ++ "first " ++ " ".intercalate (terms.map fun t => s!"| exact {wrap t}") ++ ")"

/-! ### Relations -/

def relKindOf : String → Option RelKind
  | "MORITA_EQ_TO" => some .morita
  | "MATRIX_RING_OF" => some .matrix
  | "SUBRING_OF" => some .subring
  | "IMAGE_OF" => some .image
  | "CORNER_OF" => some .corner
  | "FULL_CORNER_OF" => some .fullCorner
  | "LOCALIZATION_OF" => some .localization
  | "POLYNOMIAL_RING_OF" => some .polynomial
  | "POWER_SERIES_OF" => some .powerSeries
  | "COMPLETION_OF" => some .completion
  | "CENTER_OF" => some .center
  | _ => none

/-- The relation kind whose meta-property is `MP_<k>`. -/
def mpKindOf (mp : Name) : Option RelKind :=
  match lastStr mp with
  | "MP_1" => some .morita
  | "MP_2" => some .matrix
  | "MP_3" => some .subring
  | "MP_4" => some .image
  | "MP_7" => some .corner
  | "MP_8" => some .fullCorner
  | "MP_9" => some .localization
  | "MP_12" => some .polynomial
  | "MP_14" => some .powerSeries
  | "MP_13" => some .completion
  | "MP_10" => some .center
  | _ => none

/-- `RelSem k (ring a at member pa) (ring b at member pb)`. -/
def relSemE (k : RelKind) (a : Nat) (pa : Expr) (b : Nat) (pb : Expr) : Expr :=
  mkAppN (thy "RelSem") #[relKindE k, carrierE a pa, carrierE b pb, ringInstE a pa, ringInstE b pb]

/-- The member of ring `n` at parameter `t`, or its single member. -/
def memberE (rings : Array DartRingEntry) (n : Nat) (t? : Option Expr) : MetaM Expr := do
  match t? with
  | none => return mkConst ``PUnit.unit [2]
  | some t =>
    let (P, s) ← paramOf rings[n]!.name
    return mkApp2 (mkConst ``ULift.up [1, s]) P t

/-- A proof of `Tables.RelHas k a b` (if `has`) or `Tables.RelLacks k a b` from the relation
`e : Rel (R_a …) (R_b …)`. The universally quantified side (`a` for "has", `b` for "lacks") must
not be a single member of a family. -/
def relProof (rings : Array DartRingEntry) (e : DartRingRelationEntry) (k : RelKind) (a b : Nat)
    (has : Bool) : MetaM Expr := do
  let RRc ← instZero e.name
  let ty ← inferType RRc
  let (src, srcSide, dst, dstSide) :=
    if has then (a, e.firstSide, b, e.secondSide) else (b, e.secondSide, a, e.firstSide)
  withLocalDeclD `p (paramE src) fun p => do
    let motive ← withLocalDeclD `q (paramE dst) fun q =>
      mkLambdaFVars #[q] (if has then relSemE k a p b q else relSemE k a q b p)
    let goal := mkApp2 (mkConst ``Exists [2]) (paramE dst) motive
    -- the witness and the proof of the relation, at the statement's parameter `prm?`
    let finish (prm? : Option Expr) (body : Expr) : MetaM Expr := do
      let args := body.getAppArgs
      let dstArg := if has then args[1]! else args[0]!
      let t? := match dstSide with
        | .fixed => none
        | .family => prm?
        | .member => some dstArg.appArg!
      let q ← memberE rings dst t?
      let rel := match prm? with
        | some prm => mkApp RRc prm
        | none => RRc
      let (pa, pb) := if has then (p, q) else (q, p)
      -- only a localization needs `B` commutative (`RelSem .localization`)
      let rel ← if k == .localization then do
          let B := carrierE b pb
          let c ← synthInstance (← mkAppM `CommRing #[args[1]!])
          let commTy := mkApp (mkConst `CommRing [0]) B
          let ringB := mkApp (mkConst `Ring [0]) B
          let toRing (c : Expr) := mkApp2 (mkConst `CommRing.toRing [0]) B c
          let locE (c : Expr) :=
            mkAppN (mkConst `DartLean.LocalizationOf [0, 0]) #[carrierE a pa, B, ringInstE a pa, c]
          let eqE (c : Expr) := mkApp3 (mkConst ``Eq [1]) ringB (toRing c) (ringInstE b pb)
          let mot ← withLocalDeclD `c commTy fun cv => mkLambdaFVars #[cv] (mkAnd (eqE cv) (locE cv))
          pure <| mkApp4 (mkConst ``Exists.intro [1]) commTy mot c
            (mkApp4 (mkConst ``And.intro) (eqE c) (locE c)
              (mkApp2 (mkConst ``Eq.refl [1]) ringB (toRing c)) rel)
        else pure rel
      return mkApp4 (mkConst ``Exists.intro [2]) (paramE dst) motive q rel
    let inner ← match ty with
      | .forallE _ X _ _ =>
        if srcSide == .family then
          let (P, s) ← paramOf rings[src]!.name
          let prm := mkApp2 (mkConst ``ULift.down [1, s]) P p
          finish (some prm) (← instantiateForall ty #[prm])
        else
          let ne ← synthInstance (← mkAppM ``Nonempty #[X])
          let .sort l ← whnf (← inferType X) | throwError "parameter type expected"
          withLocalDeclD `prm X fun prm => do
            let pf ← finish (some prm) (← instantiateForall ty #[prm])
            return mkApp4 (mkConst ``Nonempty.elim [l]) X goal ne (← mkLambdaFVars #[prm] pf)
      | _ => finish none ty
    mkLambdaFVars #[p] inner

/-! ### Labels

The output names a ring, property or value statement by its index into `DartClosure.tables`;
`DartClosure.sound` is about the index. These checks tie each index to what the output prints for
it: the kernel checks `tables.prop m = P_<…>` and the ring and value statement at each index by
`rfl` (`checkLabels`), and `valueLabelOK` checks that a value statement says what its `head` and
`value` print. -/

/-- Has the kernel check, by `rfl`, that index `m` of the tables is the property `propNames[m]`,
index `n` is the ring `rings[n]` (its parameter type and carrier), and index `k` is the value
statement `vals[k]`, as theorems under `pfx`. Fails on any mismatch. -/
def checkLabels (rings : Array DartRingEntry) (propNames : Array Name) (vals : Array ValPred)
    (pfx : Name := `DartClosure.label) : MetaM Unit := do
  let check (name : Name) (α lhs rhs : Expr) (u : Level) : MetaM Unit := do
    let ty := mkApp3 (mkConst ``Eq [u]) α lhs rhs
    if let some err ← tryThm name ty (mkApp2 (mkConst ``Eq.refl [u]) α rhs) then
      throwError "label check {name} failed: {err}"
  let rpTy := mkConst `DartLean.RingProperty [0]
  for h : m in [0:propNames.size] do
    check ((pfx ++ `prop).appendIndexAfter m) rpTy (propE m) (← propAsRP propNames[m]) 2
  for h : n in [0:rings.size] do
    let r := rings[n]
    let c ← instZero r.name
    let (U, member) ← if r.family then do
        let (P, s) ← paramOf r.name
        pure (mkApp (mkConst ``ULift [1, s]) P, fun p => mkApp c (mkApp2 (mkConst ``ULift.down [1, s]) P p))
      else pure (mkConst ``PUnit [2], fun _ => c)
    let type1 := mkSort (Level.succ Level.one)
    check ((pfx ++ `param).appendIndexAfter n) type1 (paramE n) U 3
    let (ty, val) ← withLocalDeclD `p (paramE n) fun p => do
      let car ← ringCarrier (member p)
      let eq := mkApp3 (mkConst ``Eq [2]) (mkSort Level.one) (carrierE n p) car
      pure (← mkForallFVars #[p] eq,
        ← mkLambdaFVars #[p] (mkApp2 (mkConst ``Eq.refl [2]) (mkSort Level.one) car))
    let name := (pfx ++ `ring).appendIndexAfter n
    if let some err ← tryThm name ty val then throwError "label check {name} failed: {err}"
  let predTy := thy "Pred"
  for h : k in [0:vals.size] do
    check ((pfx ++ `val).appendIndexAfter k) predTy
      (mkApp2 (thy "Tables.val") tablesE (natE k)) vals[k].pred 2

/-- Whether the value statement `q`, unless it is an equation between two heads, says what its
label prints: its left side is `head` applied to the ring (`Rᵐᵒᵖ` if `aboutOp`) and nothing else,
up to coercions to a set, with every universe at `0`, and its right side prints as `value`. -/
def valueLabelOK (q : ValPred) : MetaM Bool := do
  if q.isEq then return true
  lambdaTelescope q.pred fun xs body => do
    let some R := xs[0]? | return false
    let some (_, lhs, rhs) := body.eq? | return false
    let target := if q.aboutOp then mkApp (mkConst `MulOpposite [0]) R else R
    let mut lhs := lhs
    while lhs.getAppFn.isConstOf `SetLike.coe do lhs := lhs.appArg!
    let .const head lvls := lhs.getAppFn | return false
    unless head == q.head && lvls.all (· == Level.zero) do return false
    let fi ← getFunInfo lhs.getAppFn
    let args := lhs.getAppArgs
    for h : i in [0:args.size] do
      let explicit := if h : i < fi.paramInfo.size then fi.paramInfo[i].isExplicit else true
      if explicit then
        unless ← isDefEq args[i] target do return false
    return toString (← ppExpr rhs) == q.value

/-- The head of each side of a value statement and whether that side is about `Rᵐᵒᵖ`: for
`head R = v`, only the left; for an equation `f R = g R` between two heads, both
(`MulOpposite.op ⁻¹' f Rᵐᵒᵖ = g R` has its left side about `Rᵐᵒᵖ`). -/
structure ValueSides where
  lhs : Option (Name × Bool)
  rhs : Option (Name × Bool)
  deriving Inhabited

/-- `ValueSides` of the value statement `q`. -/
def valueSides (q : ValPred) : MetaM ValueSides :=
  lambdaTelescope q.pred fun xs body => do
    let some R := xs[0]? | return default
    let some (_, lhs, rhs) := body.eq? | return default
    let side (e : Expr) := (findHead? e).map (·, mentionsOp R e)
    return ⟨side lhs, if q.isEq then side rhs else none⟩

/-! ### Everything -/

/-- What a run produced, for the JSON output. -/
structure Output where
  ringNames : Array Name
  propNames : Array Name
  /-- The value statements, atom `propNames.size + k` being `vals[k]`. -/
  vals : Array ValPred
  /-- Whether `vals[k]` passed `valueLabelOK`; the output prints no value for one that didn't. -/
  valOK : Array Bool
  /-- The two sides of each value statement, as `valueSides` reads them. -/
  valSides : Array ValueSides
  skips : Array Skip
  state : DartLean.Closure.State
  /-- Whether each ring is a family (`R_n.Param`). -/
  families : Array Bool
  /-- The links in the closure's input, each with the relation declaration it comes from and a
  proof about it: of `Tables.RelHas k dst src` for a "has" link, of `Tables.RelLacks k src dst`
  for a "lacks" one. -/
  links : Array (Link × Name × Expr)
  /-- The closure's input, as evaluated. -/
  input : Input
  /-- The declaration behind each group of `input`: units per ring, schemas per rule, links per
  relation. -/
  unitNames : Array Name
  ruleNames : Array Name
  linkNames : Array Name
  /-- The closure's state with the step that decided each fact; agrees with `state`. -/
  trace : Trace.TState

/-- The number of passes the closure may make; it stops as soon as one changes nothing. -/
def fuel : Nat := 10000

/-- Adds the tables, the input and `DartClosure.sound`, and evaluates the closure. -/
unsafe def run : MetaM Output := do
  let t0 ← IO.monoMsNow
  let progress (msg : String) : MetaM Unit := do
    IO.eprintln s!"[{((← IO.monoMsNow) - t0) / 1000}s] {msg}"
  let props ← extractDartProperties
  let rings ← extractDartRings
  let propIdx : NameMap Nat :=
    (props.foldl (init := (({} : NameMap Nat), 0)) fun (m, i) p => (m.insert p.name i, i + 1)).1
  let ringIdx : NameMap Nat :=
    (rings.foldl (init := (({} : NameMap Nat), 0)) fun (m, i) r => (m.insert r.name i, i + 1)).1
  let skips ← IO.mkRef (#[] : Array Skip)
  let skip (decl : Name) (reason : String) (byDesign := false) : MetaM Unit :=
    skips.modify (·.push ⟨decl.toString, reason, byDesign⟩)
  let nProps := props.size
  let nPropsE := mkApp (thy "Tables.nProps") tablesE
  -- `m < tables.nProps`, by evaluation
  let ltPf (m : Nat) : Expr :=
    let prop := mkApp4 (mkConst ``LT.lt [0]) (mkConst ``Nat) (mkConst ``instLTNat) (natE m) nPropsE
    mkApp3 (mkConst ``of_decide_eq_true) prop (mkApp2 (mkConst ``Nat.decLt) (natE m) nPropsE)
      (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
  -- value statements: first those about `R` in the theorems, then the rest, then the facts'
  let reg : Registry ← IO.mkRef #[]
  let theorems ← extractDartRingTheorems
  for t in theorems do
    discard <| parseTheorem propIdx nProps (lookupVal reg true false) t.name
  let mut parsed := #[]
  for t in theorems do
    parsed := parsed.push (t.name, ← parseTheorem propIdx nProps (lookupVal reg true true) t.name)
  let valueFacts ← extractDartRingFacts
  let mut factAtoms := #[]
  for f in valueFacts do
    let some n := ringIdx.find? f.ringName | continue
    let factC ← instZero f.name
    let ty ← inferType factC
    let r? ← withLocalDeclD `p (paramE n) fun p => do
      let (car, e, arg) ← if rings[n]!.family then do
          let (P, s) ← paramOf rings[n]!.name
          let prm := mkApp2 (mkConst ``ULift.down [1, s]) P p
          pure (mkApp (← instZero rings[n]!.name) prm, ← instantiateForall ty #[prm], mkApp factC prm)
        else pure (← instZero rings[n]!.name, ty, factC)
      let car ← ringCarrier car
      let instC ← synthInstance (mkApp (mkConst `Ring [0]) car)
      let some (k, r) ← lookupFact reg car instC e f.op | return none
      return some (k, r, ← mkLambdaFVars #[p] arg)
    match r? with
    | some (k, r, lam) => factAtoms := factAtoms.push (n, k, r, lam, f.name)
    | none => pure ()
  -- an equation `f R = g R` copies the values of `f` to `g`, and back: a statement `f R = v[R]`
  -- (`v` may mention the ring) gives `g R = v[R]`, registered if new, by `Eq.trans`; and any
  -- statement about `f` (also an ideal's `f R = ⊥` against `↑(f R)`, or one about `Rᵐᵒᵖ` against
  -- `op ⁻¹' f Rᵐᵒᵖ`) gives the statements about `g` that `copyTactic` proves. A copy is
  -- `(equation, source, its side, target, its side, proof)`.
  let mut copies : Array (Nat × Nat × Bool × Nat × Bool × Expr) := #[]
  let nRegistered := (← reg.get).size
  for h : i in [0:nRegistered] do
    let E := (← reg.get)[i]!
    unless E.isEq && !E.aboutOp do continue
    let (fL, gL) ← lambdaTelescope E.pred fun xs body => do
      pure (← mkLambdaFVars xs (body.getArg! 1), ← mkLambdaFVars xs (body.getArg! 2))
    for (src, dst, toLeft) in [(fL, gL, false), (gL, fL, true)] do
      let info (side : Expr) : MetaM (Option Name × Bool) := lambdaTelescope side fun xs b =>
        pure (findHead? b, mentionsOp xs[0]! b)
      let (some srcHead, srcOp) ← info src | continue
      let (some dstHead, dstOp) ← info dst | continue
      -- including the statements the other direction registered
      for h' : k in [0:(← reg.get).size] do
        let q := (← reg.get)[k]!
        unless !q.isEq && !q.aboutOp && q.head == srcHead do continue
        -- the same left side: `g R = v[R]`, registered if new
        let mut viaEq := none
        if !srcOp && !dstOp then
          if ← isDefEq (← lhsOf q.pred) src then
            let r? ← lambdaTelescope q.pred fun xs body => do
              let (R, inst) := (xs[0]!, xs[1]!)
              let d := dst.beta #[R, inst]
              let v := body.getArg! 2
              unless ← isDefEq (← inferType v) (← inferType d) do return none
              let some (t, _) ← lookupVal reg true false R inst (← mkEq d v) | return none
              let pf ← withLocalDecl `nt .instImplicit (mkApp (mkConst `Nontrivial [0]) R) fun nt => do
                let hTy := mkAnd (E.pred.beta #[R, inst]) body
                withLocalDeclD `h hTy fun hh => do
                  let hE ← mkAppM ``And.left #[hh]
                  let hv ← mkAppM ``And.right #[hh]
                  let body ← if toLeft then mkEqTrans hE hv else mkEqTrans (← mkEqSymm hE) hv
                  mkLambdaFVars #[R, inst, nt, hh] body
              return some (t, pf)
            if let some (t, pf) := r? then
              copies := copies.push (i, k, false, t, false, pf)
              viaEq := some t
        -- every other statement about `g` that a tactic proves
        for h'' : t in [0:(← reg.get).size] do
          let tq := (← reg.get)[t]!
          unless !tq.isEq && !tq.aboutOp && tq.head == dstHead && viaEq != some t do continue
          let goal ← withLocalDeclD `R (mkSort Level.one) fun R =>
            withLocalDecl `inst .instImplicit (mkApp (mkConst `Ring [0]) R) fun inst =>
            withLocalDecl `nt .instImplicit (mkApp (mkConst `Nontrivial [0]) R) fun nt => do
              let (Rop, instOp) ← ringOp R
              let onSide (p : Expr) (op : Bool) := p.beta (if op then #[Rop, instOp] else #[R, inst])
              mkForallFVars #[R, inst, nt] (mkForall `h .default
                (mkAnd (E.pred.beta #[R, inst]) (onSide q.pred srcOp)) (onSide tq.pred dstOp))
          if let some pf ← proveByTactic goal (copyTactic toLeft dstOp) then
            copies := copies.push (i, k, srcOp, t, dstOp, pf)
  let vals ← reg.get
  progress s!"{vals.size} value statements registered, {factAtoms.size} subset/dimension facts read"
  if (← IO.getEnv "CLOSURE_DEBUG").isSome then
    for q in vals do IO.eprintln s!"  {q.head} aboutOp={q.aboutOp} eq={q.isEq} = {q.value}"
  -- tables
  let rpTy := mkConst `DartLean.RingProperty [0]
  let predTy := thy "Pred"
  let propExprs ← props.mapM fun p => do
    let c ← instZero p.name
    return if p.symmetric then mkApp (mkConst `DartLean.SymmetricRingProperty.toRingProperty [0]) c else c
  let ringExprs ← rings.mapM ringEntry
  let tablesVal := mkApp4 (thy "Tables.mk") (buildTree (thy "RingEntry") 2 ringExprs 0 0)
    (buildTree rpTy 1 propExprs 0 0) (natE nProps) (buildTree predTy 1 (vals.map (·.pred)) 0 0)
  addDecl (.defnDecl (mkDefinitionValEx `DartClosure.tables [] (thy "Tables") tablesVal .abbrev
    .safe [`DartClosure.tables]))
  progress "tables built"
  checkLabels rings (props.map (·.name)) vals
  let valOK ← vals.mapM valueLabelOK
  let valSides ← vals.mapM valueSides
  for h : k in [0:vals.size] do
    unless valOK[k]! do
      skip (.mkSimple s!"value statement {k}") s!"its label ({vals[k].head} = {vals[k].value}) \
        doesn't match its statement; none of its values are printed"
  progress "labels checked"
  -- units, one group per ring
  let pfTy := mkConst ``PropertyFact
  let boolTy := mkConst ``Bool
  let pairTy := mkApp2 (mkConst ``Prod [0, 0]) pfTy boolTy
  let unitP : Expr := .lam `u pairTy (mkApp3 (thy "Interp.Holds" [1]) interpE
    (mkApp3 (mkConst ``Prod.fst [0, 0]) pfTy boolTy (.bvar 0))
    (mkApp3 (mkConst ``Prod.snd [0, 0]) pfTy boolTy (.bvar 0))) .default
  let some i₁ := propIdx.find? `DartLean.P_1 | throwError "P_1 is not a `@[dart_property]`"
  let facts ← extractDartRingProperties
  let mut unitItems : Array (Array (Expr × Expr × String)) := rings.map fun _ => #[]
  for f in facts do
    let (some m, some n) := (propIdx.find? f.propName, ringIdx.find? f.ringName)
      | skip f.name "unknown ring or property"
    let r := f.side matches .right
    let factC ← instZero f.name
    let lam ← withLocalDeclD `p (paramE n) fun p => do
      let arg ← if rings[n]!.family then do
          let (P, s) ← paramOf rings[n]!.name
          pure (mkApp factC (mkApp2 (mkConst ``ULift.down [1, s]) P p))
        else pure factC
      mkLambdaFVars #[p] arg
    let pf := mkApp5 (thy (if f.holds then "Tables.holds_true" else "Tables.holds_false"))
      tablesE (natE n) (natE m) (boolE r) lam
    unitItems := unitItems.modify n (·.push
      (mkProdE pfTy boolTy (pfE n m r) (boolE f.holds), pf, f.name.toString))
  for (n, k, r, lam, name) in factAtoms do
    unitItems := unitItems.modify n (·.push (mkProdE pfTy boolTy (pfE n (nProps + k) r) (boolE true),
      mkApp5 (thy "Tables.holds_true") tablesE (natE n) (natE (nProps + k)) (boolE r) lam,
      name.toString))
  -- a commutative ring has `P_1`
  for h : n in [0:rings.size] do
    unless rings[n].commutative do continue
    let lam? ← withLocalDeclD `p (paramE n) fun p => do
      let car ← if rings[n].family then do
          let (P, s) ← paramOf rings[n].name
          pure (mkApp (← instZero rings[n].name) (mkApp2 (mkConst ``ULift.down [1, s]) P p))
        else instZero rings[n].name
      let car ← ringCarrier car
      let some inst ← synthInstance? (← mkAppM `IsMulCommutative #[car]) | return none
      return some (← mkLambdaFVars #[p] inst)
    let some lam := lam? | continue
    unitItems := unitItems.modify n (·.push (mkProdE pfTy boolTy (pfE n i₁ false) (boolE true),
      mkApp5 (thy "Tables.holds_true") tablesE (natE n) (natE i₁) (boolE false) lam,
      s!"{rings[n].name} is commutative"))
  let mut unitGroups := #[]
  let unitNames := rings.map (·.name)
  for h : n in [0:rings.size] do
    let (l, pf) ← checkedGroup (`DartClosure.units ++ rings[n].name) pairTy unitP unitItems[n]! skips
    unitGroups := unitGroups.push (l, pf)
  progress "units checked"
  -- rules: theorems, symmetric properties, anti-automorphic rings, value exclusions and copies
  let some iA := propIdx.find? `DartLean.P_162 | throwError "P_162 is not a `@[dart_property]`"
  let hATy := mkApp3 (mkConst ``Eq [2]) rpTy (propE iA)
    (mkApp (mkConst `DartLean.SymmetricRingProperty.toRingProperty [0])
      (← instZero `DartLean.P_162))
  if let some err ← tryThm `DartClosure.P_162_eq hATy
      (mkApp2 (mkConst ``Eq.refl [2]) rpTy (propE iA)) then
    throwError "P_162's table entry: {err}"
  let hP1Ty := mkApp3 (mkConst ``Eq [2]) rpTy (propE i₁)
    (mkApp (mkConst `DartLean.SymmetricRingProperty.toRingProperty [0]) (← instZero `DartLean.P_1))
  if let some err ← tryThm `DartClosure.P_1_eq hP1Ty
      (mkApp2 (mkConst ``Eq.refl [2]) rpTy (propE i₁)) then
    throwError "P_1's table entry: {err}"
  -- value statements that read the same on `R` and `Rᵐᵒᵖᵐᵒᵖ` (`Tables.OpOpInv`), so a rule's mirror
  -- can take them off the right side (`Fml.swapOK`): the dimensions, through `opEqTerms`' lemmas
  let natTy := mkConst ``Nat
  let mut inv : List Nat := []
  let mut invE := mkApp (mkConst ``List.nil [0]) natTy
  let mut invPf := mkApp (thy "Tables.opOpInv_nil") tablesE
  for h : k in [0:vals.size] do
    let q := vals[k]
    unless !q.isEq && !q.aboutOp do continue
    let some (_, symTerms, antiTerms) := opEqTerms.find? (·.1 == q.head) | continue
    let goal ← withLocalDeclD `R (mkSort Level.one) fun R =>
      withLocalDecl `inst .instImplicit (mkApp (mkConst `Ring [0]) R) fun inst => do
        let (Rop, instOp) ← ringOp R
        let (Ropop, instOpOp) ← ringOp Rop
        mkForallFVars #[R, inst] (mkIff (q.pred.beta #[R, inst]) (q.pred.beta #[Ropop, instOpOp]))
    let terms := symTerms.map (fun t => s!"({opOfR t}).trans ({t})") ++ antiTerms
    let tac := firstExact "intro R _; let φ : R ≃+* Rᵐᵒᵖᵐᵒᵖ := RingEquiv.opOp R; " terms fun t =>
      s!"⟨fun h => Eq.trans ({t}) h, fun h => Eq.trans ({t}).symm h⟩"
    let some pf ← proveByTactic goal tac | continue
    invPf := mkAppN (thy "Tables.opOpInv_cons") #[tablesE, natE k, invE, pf, invPf]
    invE := mkApp3 (mkConst ``List.cons [0]) natTy (natE k) invE
    inv := k :: inv
  if let some err ← tryThm `DartClosure.opOp_inv (mkApp2 (thy "Tables.OpOpInv") tablesE invE) invPf then
    throwError "the value statements' op-op invariance: {err}"
  progress s!"{inv.length} value statements read the same on R and Rᵐᵒᵖᵐᵒᵖ"
  -- a theorem's schemas also get their `antiMerge` (`anti`); see `DartLean.Closure.withAnti`
  -- Every group `ruleGroup` returns is pushed onto `schemaGroups`, so `ruleNames` lines up with it.
  let ruleNames ← IO.mkRef (#[] : Array Name)
  let ruleGroup (name : Name) (H C : Expr) (iff : Bool) (pf : Expr) (anti := false) :
      MetaM (Option (Expr × Expr)) := do
    let ruleTy := mkApp4 (thy "Tables.Rule") tablesE H C (boolE iff)
    if let some err ← tryThm name ruleTy pf then
      skip name err
      return none
    ruleNames.modify (·.push name)
    let ss := mkApp5 (mkConst ``ruleSchemas) (natE nProps) invE H C (boolE iff)
    let ssPf := mkAppN (thy "Tables.ruleSchemas_valid")
      #[tablesE, invE, mkConst `DartClosure.opOp_inv, H, C, boolE iff, mkConst name]
    if anti then
      return some (mkApp3 (mkConst ``withAnti) (natE iA) (natE nProps) ss,
        mkAppN (thy "Tables.withAnti_valid") #[tablesE, natE iA, ltPf iA,
          mkConst `DartClosure.P_162_eq, ss, ssPf])
    return some (ss, ssPf)
  let mut schemaGroups := #[]
  for (t, res) in parsed do
    match res with
    | .error err => skip t err (byDesign := true)
    | .ok (H, C, iff, pf) =>
      if let some g ← ruleGroup (`DartClosure.rule ++ t) H C iff pf (anti := true) then
        schemaGroups := schemaGroups.push g
  let atomE (m : Nat) (r : Bool) := mkApp2 (mkConst ``Fml.atom) (natE m) (boolE r)
  for h : m in [0:props.size] do
    let reflE := mkApp2 (mkConst ``Eq.refl [2]) rpTy (propE m)
    if props[m].symmetric then
      let pf := mkAppN (thy "Tables.rule_symm") #[tablesE, natE m, ltPf m, ← instZero props[m].name, reflE]
      if let some g ← ruleGroup (`DartClosure.symm ++ props[m].name) (atomE m false) (atomE m true)
          true pf then
        schemaGroups := schemaGroups.push g
  for h : m in [0:props.size] do
    unless props[m].symmetric do
      let pf := mkAppN (thy "Tables.rule_anti")
        #[tablesE, natE iA, ltPf iA, mkConst `DartClosure.P_162_eq, natE m, ltPf m]
      let H := mkApp2 (mkConst ``Fml.and) (atomE iA false) (atomE m false)
      if let some g ← ruleGroup (`DartClosure.anti ++ props[m].name) H (atomE m true) false pf then
        schemaGroups := schemaGroups.push g
  -- a property whose definition includes commutativity implies `P_1` (`ofCommRingProperty`, ...)
  for h : m in [0:props.size] do
    if m == i₁ then continue
    let P := propExprs[m]!
    let goal ← withLocalDeclD `R (mkSort Level.one) fun R =>
      withLocalDecl `inst .instImplicit (mkApp (mkConst `Ring [0]) R) fun inst => do
        let hyp := mkApp3 (mkConst `DartLean.RingProperty.left [0]) P R inst
        mkForallFVars #[R, inst] (mkForall `h .default hyp (← mkAppOptM `IsMulCommutative #[R, none]))
    let some hc ← proveByTactic goal commTactic | continue
    let reflE := mkApp2 (mkConst ``Eq.refl [2]) rpTy (propE m)
    let pf := mkAppN (thy "Tables.rule_comm") #[tablesE, natE m, natE i₁, ltPf m, ltPf i₁, P, reflE,
      mkConst `DartClosure.P_1_eq, hc]
    if let some g ← ruleGroup (`DartClosure.comm ++ props[m].name) (atomE m false) (atomE i₁ false)
        false pf then
      schemaGroups := schemaGroups.push g
  -- two values of one subset/dimension exclude each other, when a tactic can tell them apart
  let ringBinders (k : Expr → Expr → Expr → MetaM Expr) : MetaM Expr :=
    withLocalDeclD `R (mkSort Level.one) fun R =>
    withLocalDecl `inst .instImplicit (mkApp (mkConst `Ring [0]) R) fun inst =>
    withLocalDecl `nt .instImplicit (mkApp (mkConst `Nontrivial [0]) R) fun nt => do
      mkForallFVars #[R, inst, nt] (← k R inst nt)
  let mut excl := 0
  for h : i in [0:vals.size] do
    for h' : j in [i+1:vals.size] do
      let (a, b) := (vals[i], vals[j])
      unless a.head == b.head && !a.isEq && !b.isEq && a.aboutOp == b.aboutOp && a.value != b.value do
        continue
      unless ← isDefEq (← lhsOf a.pred) (← lhsOf b.pred) do continue
      let goal ← ringBinders fun R inst _ =>
        pure (mkForall `h .default (a.pred.beta #[R, inst]) (mkNot (b.pred.beta #[R, inst])))
      let some pf ← proveByTactic goal exclusionTactic | continue
      let H := atomE (nProps + i) false
      let C := mkApp (mkConst ``Fml.not) (atomE (nProps + j) false)
      if let some g ← ruleGroup ((`DartClosure.excl).appendIndexAfter i |>.appendIndexAfter j) H C
          false pf then
        schemaGroups := schemaGroups.push g
        excl := excl + 1
  -- `f R = g R` and `f R = v` give `g R = v`, and back
  for (e, src, srcR, dst, dstR, pf) in copies do
    let H := mkApp2 (mkConst ``Fml.and) (atomE (nProps + e) false) (atomE (nProps + src) srcR)
    -- the sides tell apart the two directions of an equation with one head on both sides
    let name := (`DartClosure.copy).appendIndexAfter e |>.appendIndexAfter src
      |>.appendIndexAfter dst |>.appendIndexAfter (2 * srcR.toNat + dstR.toNat)
    if let some g ← ruleGroup name H (atomE (nProps + dst) dstR) false pf then
      schemaGroups := schemaGroups.push g
  -- a symmetric dimension has the same value on both sides, and so has any on an anti-automorphic
  -- ring
  let mut symm := 0
  for h : k in [0:vals.size] do
    let q := vals[k]
    unless !q.isEq && !q.aboutOp do continue
    let some (_, symTerms, antiTerms) := opEqTerms.find? (·.1 == q.head) | continue
    let A := atomE (nProps + k) false
    let B := atomE (nProps + k) true
    unless symTerms.isEmpty do
      let goal ← ringBinders fun R inst _ => do
        let (Rop, instOp) ← ringOp R
        pure (mkIff (q.pred.beta #[R, inst]) (q.pred.beta #[Rop, instOp]))
      let tac := firstExact "intro R _ _; " symTerms fun t =>
        s!"⟨fun h => Eq.trans ({t}) h, fun h => Eq.trans ({t}).symm h⟩"
      if let some pf ← proveByTactic goal tac then
        if let some g ← ruleGroup ((`DartClosure.valSymm).appendIndexAfter k) A B true pf then
          schemaGroups := schemaGroups.push g
          symm := symm + 1
    for (fwd, H, C) in (if antiTerms.isEmpty then [] else [(true, A, B), (false, B, A)]) do
      let goal ← ringBinders fun R inst _ => do
        let (Rop, instOp) ← ringOp R
        let (src, dst) := if fwd then (q.pred.beta #[R, inst], q.pred.beta #[Rop, instOp])
          else (q.pred.beta #[Rop, instOp], q.pred.beta #[R, inst])
        let anti ← mkAppM ``Nonempty #[← mkAppOptM `RingEquiv #[R, Rop, none, none, none, none]]
        pure (mkForall `h .default (mkAnd anti src) dst)
      let tac := firstExact "intro R _ _ h; obtain ⟨⟨φ⟩, h⟩ := h; " antiTerms fun t =>
        if fwd then s!"Eq.trans ({t}) h" else s!"Eq.trans ({t}).symm h"
      if let some pf ← proveByTactic goal tac then
        let H' := mkApp2 (mkConst ``Fml.and) (atomE iA false) H
        if let some g ← ruleGroup ((`DartClosure.valAnti).appendIndexAfter k |>.appendIndexAfter
            (if fwd then 0 else 1)) H' C false pf then
          schemaGroups := schemaGroups.push g
          symm := symm + 1
  -- a side-free subset has the same value on both sides
  for h : k in [0:vals.size] do
    let q := vals[k]
    unless !q.isEq && !q.aboutOp do continue
    let some (_, opEq, opEqPf) := sideFreeSubsets.find? (·.1 == q.head) | continue
    let goal ← ringBinders fun R inst _ => do
      let (Rop, instOp) ← ringOp R
      pure (mkIff (q.pred.beta #[R, inst]) (q.pred.beta #[Rop, instOp]))
    let tac := s!"(intro R _ _; have hE : {opEq} := ({opEqPf}); \
      exact ⟨fun hq => (by {copyBody true true}), fun hq => (by {copyBody false false})⟩)"
    if let some pf ← proveByTactic goal tac then
      if let some g ← ruleGroup ((`DartClosure.valSymm).appendIndexAfter k)
          (atomE (nProps + k) false) (atomE (nProps + k) true) true pf then
        schemaGroups := schemaGroups.push g
        symm := symm + 1
  progress s!"{excl} value exclusions, {copies.size} value copies, {symm} value symmetries"
  progress "rules checked"
  -- relations
  let linkTy := mkConst ``Link
  let linkP : Expr := .lam `lk linkTy (mkApp2 (thy "Interp.LinkValid" [1]) interpE (.bvar 0)) .default
  let mut linkGroups := #[]
  let mut linkNames : Array Name := #[]
  let mut links : Array (Link × Name × Expr) := #[]
  for e in ← extractDartRingRelations do
    let some k := relKindOf e.relationType
      | skip e.name s!"the closure has no relation kind for {e.relationType}" (byDesign := true)
    let (some a, some b) := (ringIdx.find? e.first, ringIdx.find? e.second)
      | skip e.name "unknown ring"
    let kE := relKindE k
    let try1 (name : Name) (has : Bool) : MetaM (Option Expr) := do
      let ty := mkAppN (thy (if has then "Tables.RelHas" else "Tables.RelLacks")) #[tablesE, kE, natE a, natE b]
      let pf? ← try pure (some (← relProof rings e k a b has))
        catch err => skip name (← err.toMessageData.toString); pure none
      let some pf := pf? | return none
      if let some err ← tryThm name ty pf then
        skip name err
        return none
      return some (mkConst name)
    let hasPf ← if !(e.firstSide matches .member) then try1 (`DartClosure.relHas ++ e.name) true
      else pure none
    let lacksPf ← if !(e.secondSide matches .member) then try1 (`DartClosure.relLacks ++ e.name) false
      else pure none
    let ab := #[tablesE, kE, natE a, natE b]
    let ba := #[tablesE, kE, natE b, natE a]
    let mut items := #[]
    if let some h := hasPf then
      items := items.push (linkE b a k true, mkAppN (thy "Tables.linkValid_has") (ab.push h), e.name.toString)
      if k == .morita then
        items := items.push (linkE b a k false, mkAppN (thy "Tables.linkValid_lacks")
          (ba.push (mkAppN (thy "Tables.relLacks_symm") #[tablesE, natE a, natE b, h])), e.name.toString)
    if let some h := lacksPf then
      items := items.push (linkE a b k false, mkAppN (thy "Tables.linkValid_lacks") (ab.push h), e.name.toString)
      if k == .morita then
        items := items.push (linkE a b k true, mkAppN (thy "Tables.linkValid_has")
          (ba.push (mkAppN (thy "Tables.relHas_symm") #[tablesE, natE a, natE b, h])), e.name.toString)
    if items.isEmpty then continue
    let nSkips := (← skips.get).size
    linkGroups := linkGroups.push (← checkedGroup (`DartClosure.links ++ e.name) linkTy linkP items skips)
    linkNames := linkNames.push e.name
    -- the links of a relation the kernel accepted whole (one rejected link drops them all here)
    if (← skips.get).size == nSkips then
      let mk (src dst : Nat) (v : Bool) : Link := { src, dst, kind := k, value := v }
      if let some h := hasPf then
        links := links.push (mk b a true, e.name, h)
        if k == .morita then
          links := links.push (mk b a false, e.name,
            mkAppN (thy "Tables.relLacks_symm") #[tablesE, natE a, natE b, h])
      if let some h := lacksPf then
        links := links.push (mk a b false, e.name, h)
        if k == .morita then
          links := links.push (mk a b true, e.name,
            mkAppN (thy "Tables.relHas_symm") #[tablesE, natE a, natE b, h])
  progress "relations checked"
  -- meta-properties, one group per relation kind
  let kindTy := mkConst ``RelKind
  let natTy := mkConst ``Nat
  let kmTy := mkApp2 (mkConst ``Prod [0, 0]) kindTy natTy
  let mpP : Expr := .lam `km kmTy (mkApp3 (thy "Interp.mp" [1]) interpE
    (mkApp3 (mkConst ``Prod.fst [0, 0]) kindTy natTy (.bvar 0))
    (mkApp3 (mkConst ``Prod.snd [0, 0]) kindTy natTy (.bvar 0))) .default
  let kinds : Array RelKind := #[.morita, .matrix, .subring, .image, .corner, .fullCorner,
    .localization, .polynomial, .powerSeries, .completion, .center]
  let mut mpItems : Array (Array (Expr × Expr × String)) := kinds.map fun _ => #[]
  for e in ← extractDartMetaProperties do
    unless e.holds do continue
    let (some k, some m) := (mpKindOf e.metaPropName, propIdx.find? e.propName) | continue
    let some i := kinds.idxOf? k | continue
    let pf := mkApp4 (mkConst ``And.intro) (mkApp4 (mkConst ``LT.lt [0]) (mkConst ``Nat)
      (mkConst ``instLTNat) (natE m) nPropsE) (← inferType (← instZero e.name)) (ltPf m)
      (← instZero e.name)
    mpItems := mpItems.modify i (·.push
      (mkProdE kindTy natTy (relKindE k) (natE m), pf, e.name.toString))
  let mut mpGroups := #[]
  for h : i in [0:kinds.size] do
    mpGroups := mpGroups.push
      (← checkedGroup ((`DartClosure.mps).appendIndexAfter i) kmTy mpP mpItems[i]! skips)
  progress "meta-properties checked"
  -- the input, its validity, and soundness
  let outer (α P : Expr) (groups : Array (Expr × Expr)) : Expr × Expr :=
    mkForallMem (mkApp (mkConst ``List [0]) α) (.lam `g (mkApp (mkConst ``List [0]) α)
      (memStmt α P (.bvar 0)) .default) groups.toList
  let (unitsL, unitsPf) := outer pairTy unitP unitGroups
  let schemaTy := mkApp (mkConst ``List [0]) (mkConst ``SLit)
  let schemaP : Expr := .lam `s schemaTy (mkApp2 (thy "Interp.SchemaValid" [1]) interpE (.bvar 0)) .default
  let (schemasL, schemasPf) := outer schemaTy schemaP schemaGroups
  let (linksL, linksPf) := outer linkTy linkP linkGroups
  let (mpsL, mpsPf) := outer kmTy mpP mpGroups
  let inputVal := mkAppN (mkConst ``Input.mk) #[natE rings.size, unitsL, schemasL, linksL, mpsL]
  addAndCompile (.defnDecl (mkDefinitionValEx `DartClosure.input [] (mkConst ``Input) inputVal
    .abbrev .safe [`DartClosure.input]))
  let inputC := mkConst `DartClosure.input
  let valid := mkAppN (mkConst `DartLean.Closure.Input.Valid.mk [1])
    #[interpE, inputC, unitsPf, schemasPf, linksPf, mpsPf]
  if let some err ← tryThm `DartClosure.valid (← inferType valid) valid then
    throwError "DartClosure.valid rejected: {err}"
  let soundPf := mkAppN (mkConst `DartLean.Closure.closure_sound [1])
    #[interpE, inputC, mkConst `DartClosure.valid, natE fuel]
  if let some err ← tryThm `DartClosure.sound (← inferType soundPf) soundPf then
    throwError "DartClosure.sound rejected: {err}"
  let bad ← badAxioms `DartClosure.sound
  unless bad.isEmpty do throwError "DartClosure.sound uses the axioms {bad}"
  progress "DartClosure.sound checked"
  let state ← evalExpr DartLean.Closure.State (mkConst ``DartLean.Closure.State) (mkApp2 (mkConst ``closure) inputC (natE fuel))
  -- the same closure, recording why each fact is decided
  let input ← evalExpr Input (mkConst ``Input) inputC
  let ruleNames ← ruleNames.get
  unless input.schemas.length == ruleNames.size && input.links.length == linkNames.size &&
      input.units.length == unitNames.size do
    throwError "group names don't line up with the closure's input"
  let trace := Trace.closure input fuel
  unless Trace.agrees trace state do
    throwError "the traced closure disagrees with DartLean.Closure.closure"
  progress "closure traced"
  return { ringNames := rings.map (·.name)
           propNames := props.map (·.name)
           vals, valOK, valSides
           skips := ← skips.get, state, links, input, unitNames, ruleNames, linkNames, trace
           families := rings.map (·.family) }

end ComputeClosure
