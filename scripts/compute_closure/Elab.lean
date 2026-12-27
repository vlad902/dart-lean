import Lean
import DartLean.Attributes
import DartLean.Slop.Closure.Clause
import compute_closure.Trace
import compute_closure.MetaImplications

/-!
# Building the closure's input and its validity proof

Reads the `@[dart_*]` declarations of an environment that imports `DartLean`, and adds:

* `DartClosure.tables`: the rings (with their local statements), properties and value statements,
  as binary trees (`DartLean.Closure.Tables`);
* `DartClosure.input`: the closure's input (`DartLean.Closure.Input`);
* `DartClosure.sound`: every property fact of `closure DartClosure.input fuel` holds,
  an instance of `DartLean.Closure.closure_sound`.

*Value statements* are the subset/dimension values the theorems and `@[dart_ring_fact]`s mention
(`ringClassicalKrullDim R = 1`, `Ring.jacobson R = ⊥`), each a closed `fun R [Ring R] => …`. A fact
whose value doesn't mention the ring and matches none gets its own, from a statement with the same
head or `dimLhsTemplates` (`plainTemplates`); so does a theorem's statement about `Rᵐᵒᵖ`, read on
the right, so that one statement never gets two atoms. Besides the theorems, they get rules telling
two values of one subset or dimension apart (`exclusionTactic`), and rules copying values along the
*equations* (`equations`): a theorem's equation between two subsets or dimensions (`f R = g R`,
either side possibly about `Rᵐᵒᵖ`), a side-free subset's `op ⁻¹' f Rᵐᵒᵖ = f R`
(`sideFreeSubsets`), a symmetric dimension's `f Rᵐᵒᵖ = f R`, and any dimension's on an
anti-automorphic ring, `P_162` (`opEqTerms`; the same lemmas show a dimension reads the same on
`R` and `Rᵐᵒᵖᵐᵒᵖ`, so a rule with a dimension on the right gets its mirror too). The copies run to
a fixpoint, registering the value statements they reach (see "Uniform values" below). Every
property's two sides agree on an anti-automorphic ring too (`rule_anti`); commutative rings are
covered through the tagged `T_497` and `T_496` (commutative ⟹ involutive ⟹ anti-automorphic). A
property whose definition includes commutativity implies `P_1` (`commTactic`, `rule_comm`). Those
proofs come from tactics run here; a rule whose tactic fails is just left out.

A value that mentions the ring (`R_216.m`) or a family's parameter (`↑prm.n`) has no value
statement, since a value statement is about every ring: it is a *local* statement of its ring, a
unit there, copied along the same equations by ring schemas (see "Local values" below,
`ringLocals`).

Every proof is checked by the kernel as it is added (`tryThm`; independent groups and label
checks in parallel, `tryThms`), and `DartClosure.sound` may use no axiom beyond `propext`,
`Classical.choice` and `Quot.sound`. The kernel also checks that each index of the tables holds
the ring, property, value statement or local statement the output names for it, and each label is checked against its statement's shape (see "Labels" below). Any
rejection stops the run with the kernel's error, naming the declaration (or the item of a group);
so does a rule whose formulas mention a local atom. Proofs are grouped one theorem per ring (units,
ring schemas), per declaration (rules, relations) and per relation kind (meta-properties): checking
one proof of everything is several times slower. The only declarations left out are those the
closure doesn't cover (`Skip`): theorems it can't read as a rule, and relations of a kind with no
`RelKind`.

The input's meta-properties are the tagged `@[dart_metaproperty]` ones and those they give along
`mpImplications` (`MetaImplications.lean`), each of those a kernel-checked theorem
`DartClosure.mpForward.MP_<k>.P_<m>`: the implication lemma applied to the proofs of its
hypotheses, tagged or derived before it.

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

/-- A declaration the closure doesn't cover, and why: a theorem it can't read as a rule, or a
relation of a kind it has no `RelKind` for. -/
structure Skip where
  decl : String
  reason : String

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
  if debug.skipKernelTC.get (← getOptions) then
    throwError "tryThm needs kernel type checking enabled"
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

/-- Imported constants known to depend only on `stdAxioms`. Only imported ones, which can't change
during a run, unlike the constants the closure adds. -/
initialize cleanImportedRef : IO.Ref (Std.HashSet Name) ← IO.mkRef {}

/-- The axioms the imported constant `c` uses that aren't in `stdAxioms`.

`collectAxioms` walks all `c` depends on again on every call, so this first walks only what no
earlier call has. If that meets no other axiom, then neither does anything it visited, as all they
depend on was visited now or before, and they are remembered. Otherwise nothing is, and
`collectAxioms` gives the answer. -/
def importedBadAxioms (c : Name) : CoreM (Array Name) := do
  let env ← getEnv
  let kenv := env.checked.get
  let clean ← cleanImportedRef.get
  let mut seen : Std.HashSet Name := {}
  let mut todo := #[c]
  while !todo.isEmpty do
    let d := todo.back!
    todo := todo.pop
    if clean.contains d || seen.contains d then continue
    seen := seen.insert d
    let some info := kenv.find? d | throwError "{c} depends on the unknown constant {d}"
    if (env.getModuleIdxFor? d).isNone then
      throwError "the imported constant {c} depends on {d}, which isn't imported"
    -- a theorem whose proof isn't loaded is an axiom here too
    if info matches .axiomInfo _ && !stdAxioms.contains d then
      return (← collectAxioms c).filter (!stdAxioms.contains ·)
    todo := todo ++ info.type.getUsedConstants
    if let some v := info.value? (allowOpaque := true) then todo := todo ++ v.getUsedConstants
    if let .inductInfo v := info then todo := todo ++ v.ctors
  cleanImportedRef.modify fun s => seen.fold (·.insert ·) s
  return #[]

/-- The axioms the constant `c` uses, memoized in the state across calls: for an imported constant
only those outside `stdAxioms` (`importedBadAxioms`), for a theorem, definition or opaque of this run
those of its type and value. Without the memo, every closure constant would walk
`DartClosure.tables` again. -/
partial def axiomsMemo (c : Name) : StateRefT (NameMap NameSet) CoreM NameSet := do
  if let some s := (← get).find? c then return s
  -- a cycle, if any, sees nothing more
  modify (·.insert c {})
  let env ← getEnv
  let own (es : List Expr) (acc : NameSet) : StateRefT (NameMap NameSet) CoreM NameSet :=
    es.foldlM (init := acc) fun acc e => e.getUsedConstants.foldlM (init := acc) fun acc d =>
      return (← axiomsMemo d).foldl NameSet.insert acc
  let r ← if (env.getModuleIdxFor? c).isSome then
      pure ((← importedBadAxioms c).foldl NameSet.insert {})
    else match env.checked.get.find? c with
      | some (.thmInfo v) => own [v.type, v.value] {}
      | some (.defnInfo v) => own [v.type, v.value] {}
      | some (.opaqueInfo v) => own [v.type, v.value] {}
      | some (.axiomInfo v) => own [v.type] (NameSet.empty.insert c)
      | some _ => pure ((← collectAxioms c).foldl NameSet.insert {})
      | none => pure {}
  modify (·.insert c r)
  return r

/-- `tryThm` for theorems none of which mentions another: the kernel checks them in parallel, each
against the current environment, then each one it accepts is added without a second check (it is
the declaration the kernel just accepted, in the same environment). -/
def tryThms (thms : Array (Name × Expr × Expr)) : CoreM (Array (Option String)) := do
  if debug.skipKernelTC.get (← getOptions) then
    throwError "tryThms needs kernel type checking enabled"
  if Elab.async.get (← getOptions) then
    throwError "tryThms needs `Elab.async` off, so that `addDecl` reports kernel errors"
  let opts ← getOptions
  let kenv := (← getEnv).toKernelEnv
  let decl (name : Name) (type value : Expr) : Declaration :=
    .thmDecl { name, levelParams := [], type, value, all := [name] }
  let tasks : Array (Task (Except Kernel.Exception Unit)) :=
    thms.map fun (name, type, value) => Task.spawn fun _ =>
      (Kernel.Environment.addDecl kenv opts (decl name type value)).map fun _ => ()
  let mut out := #[]
  for h : i in [0:thms.size] do
    let (name, type, value) := thms[i]
    match tasks[i]!.get with
    | .error e => out := out.push (some (← (e.toMessageData opts).toString))
    | .ok () =>
      withOptions (debug.skipKernelTC.set · true) <| addDecl (decl name type value)
      unless ((← getEnv).checked.get.find? name).isSome do
        throwError "{name} was added, but it is not in the kernel-checked environment"
      out := out.push none
  return out

/-- Adds each theorem `name : ∀ x ∈ [xs], P x` of `groups` (`tryThms`), returning the lists and the
theorems. If the kernel rejects one, fails with the first item whose proof the kernel rejects (by
its label) and the kernel's error. -/
def checkedGroups (groups : Array (Name × Expr × Expr × Array (Expr × Expr × String))) :
    CoreM (Array (Expr × Expr)) := do
  let built : Array (Name × Expr × Expr × Expr) := groups.map fun (name, α, P, items) =>
    let (l, pf) := mkForallMem α P (items.toList.map fun (x, px, _) => (x, px))
    (name, memStmt α P l, pf, l)
  let errs ← tryThms (built.map fun (name, ty, pf, _) => (name, ty, pf))
  for h : g in [0:groups.size] do
    let some err := errs[g]! | continue
    let (name, _, P, items) := groups[g]
    for h : i in [0:items.size] do
      let (x, px, label) := items[i]
      if let some e ← tryThm ((name ++ `item).appendIndexAfter i) (mkApp P x).headBeta px then
        throwError "the kernel rejected {label} (in {name}): {e}"
    throwError "the kernel rejected {name}: {err}"
  return built.map fun (name, _, _, l) => (l, mkConst name)

/-- `checkedGroups` for one group. -/
def checkedGroup (name : Name) (α P : Expr) (items : Array (Expr × Expr × String)) :
    CoreM (Expr × Expr) :=
  return (← checkedGroups #[(name, α, P, items)])[0]!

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

/-- The tree holding `xs[c - 1]` at code `c` (see `DartLean.Closure.BTree`). -/
partial def buildTree (α : Expr) (u : Level) (xs : Array Expr) (d acc : Nat) : Expr :=
  let c := 2 ^ d + acc
  if c > xs.size then mkApp (thy "BTree.leaf" [u]) α
  else mkApp4 (thy "BTree.node" [u]) α (buildTree α u xs (d + 1) acc) xs[c - 1]!
    (buildTree α u xs (d + 1) (acc + 2 ^ d))

/-- `RingEntry` for the ring `r` at universe 0, the carrier given as a function of the parameter,
with the local statements `locals` (each `fun p => …`). -/
def ringEntry (r : DartRingEntry) (locals : Array Expr) : MetaM Expr := do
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
    let predTy := mkForall `p .default U (mkSort Level.zero)
    return mkAppN (thy "RingEntry.mk") #[U, ← mkLambdaFVars #[p] car, ← mkLambdaFVars #[p] ring,
      ← mkLambdaFVars #[p] nt, buildTree predTy 1 locals 0 0]

/-- Property `name` as a `RingProperty.{0}`, as the tables hold it. -/
def propAsRP (name : Name) : MetaM Expr := do
  let c ← instZero name
  let ty ← whnfR (← inferType c)
  return if ty.isAppOf `DartLean.SymmetricRingProperty then
    mkApp (mkConst `DartLean.SymmetricRingProperty.toRingProperty [0]) c else c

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

/-- The atom numbers of the formula `f` (a `Fml` term), `none` for one that isn't a numeral. -/
partial def fmlAtoms (f : Expr) : Array (Option Nat) :=
  if f.isAppOfArity ``Fml.atom 2 then #[(f.getArg! 0).nat? <|> (f.getArg! 0).rawNatLit?]
  else f.getAppArgs.foldl (· ++ fmlAtoms ·) #[]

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

/-- Elaborates the term `t`, with every universe it leaves open at `0` and no metavariables left. -/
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
    -- a universe the term leaves open (`globalDimension.{v} R`'s modules) is `0`, like every
    -- universe of the closure
    let e := e.replaceLevel fun l => if l.isMVar then some Level.zero else none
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

The output names a ring, property, value statement or local statement by its index into
`DartClosure.tables`; `DartClosure.sound` is about the index. These checks tie each index to what
the output prints for it: the kernel checks `tables.prop m = P_<…>` and the ring, value statement
and local statement at each index by `rfl` (`checkLabels`), and `valueLabelError?` checks that a
value statement says what its `head` and `value` print, as `ringLocals` checks for each local
statement (`lhsIs`). Any failure stops the run. -/

/-- Has the kernel check, by `rfl`, that index `m` of the tables is the property `propNames[m]`,
index `n` is the ring `rings[n]` (its parameter type and carrier), and index `k` is the value
statement `vals[k]`, as theorems under `pfx`. Fails on any mismatch. -/
def checkLabels (rings : Array DartRingEntry) (propNames : Array Name) (vals : Array ValPred)
    (locals : Array (Array Expr)) (pfx : Name := `DartClosure.label) : MetaM Unit := do
  let mut thms : Array (Name × Expr × Expr) := #[]
  let eqRfl (name : Name) (α lhs rhs : Expr) (u : Level) : Name × Expr × Expr :=
    (name, mkApp3 (mkConst ``Eq [u]) α lhs rhs, mkApp2 (mkConst ``Eq.refl [u]) α rhs)
  let rpTy := mkConst `DartLean.RingProperty [0]
  for h : m in [0:propNames.size] do
    thms := thms.push <| eqRfl ((pfx ++ `prop).appendIndexAfter m) rpTy (propE m)
      (← propAsRP propNames[m]) 2
  for h : n in [0:rings.size] do
    let r := rings[n]
    let c ← instZero r.name
    let (U, member) ← if r.family then do
        let (P, s) ← paramOf r.name
        pure (mkApp (mkConst ``ULift [1, s]) P, fun p => mkApp c (mkApp2 (mkConst ``ULift.down [1, s]) P p))
      else pure (mkConst ``PUnit [2], fun _ => c)
    let type1 := mkSort (Level.succ Level.one)
    thms := thms.push <| eqRfl ((pfx ++ `param).appendIndexAfter n) type1 (paramE n) U 3
    let (ty, val) ← withLocalDeclD `p (paramE n) fun p => do
      let car ← ringCarrier (member p)
      let eq := mkApp3 (mkConst ``Eq [2]) (mkSort Level.one) (carrierE n p) car
      pure (← mkForallFVars #[p] eq,
        ← mkLambdaFVars #[p] (mkApp2 (mkConst ``Eq.refl [2]) (mkSort Level.one) car))
    thms := thms.push ((pfx ++ `ring).appendIndexAfter n, ty, val)
  let predTy := thy "Pred"
  for h : k in [0:vals.size] do
    thms := thms.push <| eqRfl ((pfx ++ `val).appendIndexAfter k) predTy
      (mkApp2 (thy "Tables.val") tablesE (natE k)) vals[k].pred 2
  for h : n in [0:locals.size] do
    let locTy := mkForall `p .default (paramE n) (mkSort Level.zero)
    for h' : j in [0:locals[n].size] do
      thms := thms.push <| eqRfl ((pfx ++ `loc).appendIndexAfter n |>.appendIndexAfter j) locTy
        (mkApp3 (thy "Tables.loc") tablesE (natE n) (natE j)) locals[n][j] 2
  let errs ← tryThms thms
  for h : i in [0:thms.size] do
    if let some err := errs[i]! then throwError "label check {thms[i].1} failed: {err}"

/-- Whether `lhs` is `head` applied to `target` and nothing else, up to coercions to a set, with
every universe at `0`. -/
def lhsIs (lhs target : Expr) (head : Name) : MetaM Bool := do
  let mut lhs := lhs
  while lhs.getAppFn.isConstOf `SetLike.coe do lhs := lhs.appArg!
  let .const h lvls := lhs.getAppFn | return false
  unless h == head && lvls.all (· == Level.zero) do return false
  let fi ← getFunInfo lhs.getAppFn
  let args := lhs.getAppArgs
  for h : i in [0:args.size] do
    let explicit := if h : i < fi.paramInfo.size then fi.paramInfo[i].isExplicit else true
    if explicit then
      unless ← isDefEq args[i] target do return false
  return true

/-- Why the value statement `q`, unless it is an equation between two heads, doesn't say what its
label prints, if it doesn't: its left side must be `head` applied to the ring (`Rᵐᵒᵖ` if
`aboutOp`) and nothing else, up to coercions to a set, with every universe at `0`, and its right
side must print as `value`. -/
def valueLabelError? (q : ValPred) : MetaM (Option String) := do
  if q.isEq then return none
  lambdaTelescope q.pred fun xs body => do
    let some R := xs[0]? | return some "it is not a statement about a ring"
    let some (_, lhs, rhs) := body.eq? | return some "it is not an equation"
    let target := if q.aboutOp then mkApp (mkConst `MulOpposite [0]) R else R
    unless ← lhsIs lhs target q.head do
      return some s!"its left side {← ppExpr lhs} is not {q.head} applied to {← ppExpr target}"
    let printed := toString (← ppExpr rhs)
    unless printed == q.value do return some s!"its value prints as {printed}"
    return none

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

/-! ### Local values

A subset/dimension value that mentions the ring (`R_216.m`, `{x : R_49 | x.fst = 0}`) or a
family's parameter (`↑prm.n`) has no value statement; it is a *local* statement of its ring
(`RingEntry.locals`, `DartLean/Slop/Closure/Model.lean`), about the ring's member, in a canonical
form: for a subset, `(head S : Set S) = V` with `S` the ring or its opposite; for a dimension, the
head's
`DartFactSpec.lhsTemplate` at `S`, `= v`. A *cell* is the head with whether `S` is the opposite.

Each `@[dart_ring_fact]` stating such a value is a unit of its ring. Each local value is copied
across every *equation* that could hold at the ring, each copy a ring schema `¬ E ∨ ¬ (f = V) ∨
(g = V')` (`Tables.ringSchema_imp₂`; `¬ (f = V) ∨ (g = V')` when `E` holds for every ring,
`Tables.ringSchema_imp`), until no new local value comes up:

* an equation atom `f R = g R`, read on the left (about the ring) or the right (about its
  opposite), whichever way the closure decides it;
* a side-free subset's `op ⁻¹' f Rᵐᵒᵖ = f R` (`sideFreeSubsets`) and a symmetric dimension's
  `f Rᵐᵒᵖ = f R` (`opEqTerms`), for every ring;
* any other dimension's `f Rᵐᵒᵖ = f R`, with `E` the ring's `P_162` atom (anti-automorphic).

A copy across `op ⁻¹' f Rᵐᵒᵖ = g R` takes `V` to `MulOpposite.op '' V` (and back to
`MulOpposite.op ⁻¹' V`), removing `op '' (op ⁻¹' W)` and `op ⁻¹' (op '' W)` (`simplify`). Each
direction of each equation is one kernel-checked lemma about every ring, `∀ R V, E R → f R = V →
g R = V'` (`DartClosure.copyStep.*`, proved by `stepTactic`; the symmetries are
`DartClosure.sideMove.*` and `DartClosure.sideMoveAnti.*`), which each ring schema instantiates
(`copySteps`, which the value statements' copies share, see "Uniform values"). A lemma whose proof
the kernel rejects stops the run. -/

/-- A subset or dimension of the ring (`op = false`) or of its opposite. -/
structure Cell where
  head : Name
  op : Bool
  deriving BEq, Hashable, Inhabited, Repr

/-- The canonical left side of each head's statements, `fun (R : Type) [Ring R] => …`, and whether
it is a dimension: `(head R : Set R)` for a subset (the maximal ideal, which needs an
`IsLocalRing` instance, has none), `DartFactSpec.lhsTemplate` for a dimension. -/
def templates : MetaM (Array (Name × Expr × Bool)) := do
  let mut out := #[]
  for s in dartFactSpecs do
    for h in s.heads do
      if out.any (·.1 == h) then continue
      let t := if s.isDimension then s.lhsTemplate.getD "" else
        s!"fun (R : Type) [Ring R] => ({h} R : Set R)"
      if let some e ← elabClosed t then out := out.push (h, e, s.isDimension)
  return out

/-- What makes an equation hold at a ring. -/
inductive Premise where
  /-- The equation is value statement `k`, an atom of the closure. -/
  | atom (k : Nat)
  /-- `pf : ∀ R [Ring R], E R`. -/
  | always (pf : Expr)
  /-- `pf : ∀ R [Ring R], Nonempty (R ≃+* Rᵐᵒᵖ) → E R`, used where the closure decides `P_162`. -/
  | anti (pf : Expr)
  deriving Inhabited

/-- One side of an equation: its head, and whether it is about `Rᵐᵒᵖ`. -/
structure Side where
  head : Name
  op : Bool
  deriving Inhabited

/-- An equation `fun R [Ring R] => a R = b R` between two subsets or dimensions, with the lemma for
each direction it copies values in that the kernel accepted (`toLeft`: from `b` to `a`). -/
structure VEq where
  pred : Expr
  lhs : Side
  rhs : Side
  premise : Premise
  label : String
  steps : Array (Bool × Name) := #[]
  deriving Inhabited

/-- How `stepLemma`'s lemmas are proved, with `hE : a = b` and `hq : f R = V` substituted. -/
def stepTactic : String :=
  "(intro R _ V hE hq; subst hq; first | exact hE | exact hE.symm | (rw [hE]; done) | \
    (rw [← hE]; done) | (rw [hE, Set.image_preimage_eq _ MulOpposite.op_surjective]; done) | \
    (rw [← hE, Set.image_preimage_eq _ MulOpposite.op_surjective]; done) | \
    (rw [hE]; " ++ setEqCloser ++ ") | (rw [← hE]; " ++ setEqCloser ++ "))"

/-- Closes `∀ R [Ring R], W = V` for two sets that are equal by computation, possibly across
`MulOpposite.op` (`op '' Set.univ = Set.univ`): `setEqCloser`, or after turning `op ''` into
`unop ⁻¹'`. -/
def opSetCloser : String :=
  "(intro R _; first | (" ++ setEqCloser ++ ") | (rw [Set.image_eq_preimage_of_inverse \
    MulOpposite.unop_op MulOpposite.op_unop]; " ++ setEqCloser ++ "))"

/-- `@MulOpposite.op R`. -/
def opFn (R : Expr) : Expr := mkApp (mkConst `MulOpposite.op [0]) R

/-- The side of a value statement `e` about `R`, if its head has a template. -/
def sideOf? (tmpls : Array (Name × Expr × Bool)) (R e : Expr) : Option Side := do
  let h ← findHead? e
  guard (tmpls.any (·.1 == h))
  return ⟨h, mentionsOp R e⟩

/-- The cell a side reads at a ring: on the right, a statement about `Rᵐᵒᵖ`; none for a side
already about `Rᵐᵒᵖ` read on the right. -/
def Side.cellAt (s : Side) (right : Bool) : Option Cell :=
  if right then (if s.op then none else some ⟨s.head, true⟩) else some ⟨s.head, s.op⟩

/-- The canonical left side of `cell` at the ring `X` (`Xop` its opposite). -/
def canonLhs (tmpls : Array (Name × Expr × Bool)) (cell : Cell) (X inst Xop instOp : Expr) :
    Option Expr := do
  let (_, t, _) ← tmpls.find? (·.1 == cell.head)
  return t.beta (if cell.op then #[Xop, instOp] else #[X, inst])

/-- The lemma `∀ R [Ring R] V, E R → src R = V → dst R = V'` for copying along `E` towards its
left side (`toLeft`) or its right side, added as `name` if `stepTactic` proves it. Fails if the
kernel rejects the proof. -/
def stepLemma (tmpls : Array (Name × Expr × Bool)) (E : VEq) (toLeft : Bool) (name : Name) :
    MetaM Bool := do
  let (src, dst) := if toLeft then (E.rhs, E.lhs) else (E.lhs, E.rhs)
  let some (_, _, isDim) := tmpls.find? (·.1 == src.head) | return false
  let goal? ← withLocalDeclD `R (mkSort Level.one) fun R =>
    withLocalDecl `inst .instImplicit (mkApp (mkConst `Ring [0]) R) fun inst => do
      let (Rop, instOp) ← ringOp R
      let (some cS, some cD) := (canonLhs tmpls ⟨src.head, src.op⟩ R inst Rop instOp,
        canonLhs tmpls ⟨dst.head, dst.op⟩ R inst Rop instOp) | return none
      withLocalDeclD `V (← inferType cS) fun V => do
        let V' ← if isDim then pure V else match src.op, dst.op with
          | false, true => mkAppM `Set.image #[opFn R, V]
          | true, false => mkAppM `Set.preimage #[opFn R, V]
          | _, _ => pure V
        unless ← isDefEq (← inferType cD) (← inferType V') do return none
        let body ← mkArrow (E.pred.beta #[R, inst]) (← mkArrow (← mkEq cS V) (← mkEq cD V'))
        return some (← mkForallFVars #[R, inst, V] body)
  let some goal := goal? | return false
  let some pf ← proveByTactic goal stepTactic | return false
  if let some err ← tryThm name goal pf then
    throwError "the kernel rejected the copy lemma {name} ({E.label}): {err}"
  return true

/-- The equations: the closure's equation atoms, then the side-free subsets' and the dimensions'
symmetries, each with its kernel-checked copy lemmas. -/
def equations (tmpls : Array (Name × Expr × Bool)) (vals : Array ValPred) :
    MetaM (Array VEq) := do
  let mut out := #[]
  for h : k in [0:vals.size] do
    let q := vals[k]
    unless q.isEq && !q.aboutOp do continue
    let sides? ← lambdaTelescope q.pred fun xs body => do
      let some (_, a, b) := body.eq? | return none
      return (sideOf? tmpls xs[0]! a).bind fun l => (sideOf? tmpls xs[0]! b).map (l, ·)
    let some (l, r) := sides? | continue
    out := out.push { pred := q.pred, lhs := l, rhs := r, premise := .atom k,
                      label := s!"{q.head} = {q.value}" }
  -- `∀ R [Ring R], stmt R`, or with `Nonempty (R ≃+* Rᵐᵒᵖ)` first if `anti`, by `tac`
  let lemma (name : Name) (pred : Expr) (anti : Bool) (tac : String) : MetaM (Option Expr) := do
    let goal ← withLocalDeclD `R (mkSort Level.one) fun R =>
      withLocalDecl `inst .instImplicit (mkApp (mkConst `Ring [0]) R) fun inst => do
        let (Rop, _) ← ringOp R
        let body := pred.beta #[R, inst]
        let body ← if anti then
            mkArrow (← mkAppM ``Nonempty #[← mkAppOptM `RingEquiv #[R, Rop, none, none, none, none]])
              body
          else pure body
        mkForallFVars #[R, inst] body
    let some pf ← proveByTactic goal tac | return none
    if let some err ← tryThm name goal pf then throwError "the kernel rejected {name}: {err}"
    return some (mkConst name)
  -- `fun R [Ring R] => lhs (Rᵐᵒᵖ) = lhs R` (through `op ⁻¹'` for a subset)
  let symPred (head : Name) : MetaM (Option Expr) := do
    let some (_, t, isDim) := tmpls.find? (·.1 == head) | return none
    withLocalDeclD `R (mkSort Level.one) fun R =>
      withLocalDecl `inst .instImplicit (mkApp (mkConst `Ring [0]) R) fun inst => do
        let (Rop, instOp) ← ringOp R
        let a := t.beta #[Rop, instOp]
        let a ← if isDim then pure a else mkAppM `Set.preimage #[opFn R, a]
        mkLambdaFVars #[R, inst] (← mkEq a (t.beta #[R, inst]))
  for (head, _, pfStr) in sideFreeSubsets do
    let some pred ← symPred head | continue
    let some pf ← lemma (`DartClosure.sideMove ++ head) pred false s!"(intro R _; exact ({pfStr}))"
      | continue
    out := out.push { pred, lhs := ⟨head, true⟩, rhs := ⟨head, false⟩, premise := .always pf,
                      label := s!"{head} is side-free" }
  for (head, symTerms, antiTerms) in opEqTerms do
    let some pred ← symPred head | continue
    unless symTerms.isEmpty do
      if let some pf ← lemma (`DartClosure.sideMove ++ head) pred false
          (firstExact "intro R _; " symTerms id) then
        out := out.push { pred, lhs := ⟨head, true⟩, rhs := ⟨head, false⟩, premise := .always pf,
                          label := s!"{head} is symmetric" }
    unless antiTerms.isEmpty do
      if let some pf ← lemma (`DartClosure.sideMoveAnti ++ head) pred true
          (firstExact "intro R _ h; obtain ⟨φ⟩ := h; " antiTerms id) then
        out := out.push { pred, lhs := ⟨head, true⟩, rhs := ⟨head, false⟩, premise := .anti pf,
                          label := s!"{head} on an anti-automorphic ring" }
  -- each direction's lemma
  let mut res := #[]
  for h : i in [0:out.size] do
    let mut E := out[i]
    for toLeft in [false, true] do
      let name := (`DartClosure.copyStep).appendIndexAfter i |>.appendIndexAfter toLeft.toNat
      if ← stepLemma tmpls E toLeft name then E := { E with steps := E.steps.push (toLeft, name) }
    res := res.push E
  return res

/-- The ring namespace `DartLean.R_<n>` that `n` is, or is inside. -/
def ringNamespace? : Name → Option Name
  | n@(.str `DartLean s) => match s.splitOn "_" with
    | ["R", k] => if k.length > 0 && k.all Char.isDigit then some n else none
    | _ => none
  | .str p _ => ringNamespace? p
  | _ => none

/-- Each ring namespace with the namespaces inside it that hold a declaration, computed once. -/
initialize ringNamespacesRef : IO.Ref (Option (NameMap NameSet)) ← IO.mkRef none

def ringNamespaces : MetaM (NameMap NameSet) := do
  if let some m ← ringNamespacesRef.get then return m
  let m : NameMap NameSet := (← getEnv).constants.fold (init := {}) fun acc n _ =>
    let ns := n.getPrefix
    match ringNamespace? ns with
    | some r => acc.insert r (((acc.find? r).getD {}).insert ns)
    | none => acc
  ringNamespacesRef.set (some m)
  return m

/-- The namespaces `ppValue` opens besides `DartLean` (`withRingNamespaces`). -/
initialize valueOpensRef : IO.Ref (List OpenDecl) ← IO.mkRef []

/-- An `Expr` compared with its binder names (`Expr.equal`), which printing shows. -/
structure ExprKey where
  e : Expr

instance : BEq ExprKey := ⟨fun a b => a.e.equal b.e⟩
instance : Hashable ExprKey := ⟨fun a => hash a.e⟩

/-- `ppValue`'s results inside the innermost `withRingNamespaces`, if any: it prints the same
value many times (each copy reaching a local value prints it). Kept only there, where the
namespaces opened and the local context (the family parameter) stay put. -/
initialize ppCacheRef : IO.Ref (Option (Std.HashMap ExprKey String)) ← IO.mkRef none

/-- Runs `k` with `ppValue` opening the namespace of the ring `ring` and those inside it. -/
def withRingNamespaces {α : Type} (ring : Name) (k : MetaM α) : MetaM α := do
  let nss := ((← ringNamespaces).find? ring).getD {}
  let saved ← valueOpensRef.get
  let savedCache ← ppCacheRef.get
  valueOpensRef.set (nss.toList.map (OpenDecl.simple · []))
  ppCacheRef.set (some {})
  try k finally
    valueOpensRef.set saved
    ppCacheRef.set savedCache

/-- Namespaces `ppValue` always opens, with their scoped notation (`ℵ₀`, `𝔠`, `#`, `R[X]`, …): the
ones ring files open most. A name they make ambiguous stays qualified. -/
def valueOpenNamespaces : List Name :=
  [`Cardinal, `MulOpposite, `Polynomial, `MvPolynomial, `PowerSeries, `TrivSqZeroExt]

/-- The environment `ppValue` prints in, once computed: the first one it ran in, with
`valueOpenNamespaces`' scoped entries active. Activating them takes milliseconds, so it is done
once rather than for each value; the declarations added afterwards (the closure's own) never occur
in a value. -/
initialize ppEnvRef : IO.Ref (Option Environment) ← IO.mkRef none

/-- The environment `ppValue` prints in (`ppEnvRef`). -/
def ppEnv : MetaM Environment := do
  if let some env ← ppEnvRef.get then return env
  let env ← withoutModifyingEnv do
    for ns in valueOpenNamespaces do activateScoped ns
    getEnv
  ppEnvRef.set env
  return env

/-- `value` printed as on the site: in the namespace `DartLean`, with `valueOpenNamespaces` and the
current ring's namespaces open (`withRingNamespaces`), so that a stated value and one the closure
derives print alike however the stating file was set up. -/
def ppValue (e : Expr) : MetaM String := do
  if let some c ← ppCacheRef.get then
    if let some str := c[ExprKey.mk e]? then return str
  let str ← ppValueUncached e
  ppCacheRef.modify (·.map (·.insert ⟨e⟩ str))
  return str
where ppValueUncached (e : Expr) : MetaM String := do
  let ds := (`DartLean :: valueOpenNamespaces).map (OpenDecl.simple · []) ++ (← valueOpensRef.get)
  let inNs (c : Core.Context) : Core.Context :=
    { c with currNamespace := `DartLean, openDecls := ds }
  -- the scoped notation only while printing, so no scoped instance or simp lemma reaches the closure
  withoutModifyingEnv do
    setEnv (← ppEnv)
    -- as the lakefile's `leanOptions` set it
    withOptions (·.setBool `pp.unicode.fun true) <| withTheReader Core.Context inNs do
      return toString (← ppExpr e)

/-- The value the `@[dart_ring_fact]` declaration `name` states, printed by `ppValue`
(`fallback` if its statement is not an equation). -/
def statedValue (name : Name) (fallback : String) : MetaM String := do
  forallTelescope (← getConstInfo name).type fun _ body => do
    let some (_, _, rhs) := body.eq? | return fallback
    ppValue rhs

/-- `statedValue` of every `@[dart_ring_fact]` declaration. -/
def statedValues : MetaM (NameMap String) := do
  let mut m : NameMap String := {}
  for e in dartRingFactExtension.getState (← getEnv) do
    m := m.insert e.name (← withRingNamespaces e.ringName (statedValue e.name e.value))
  return m

/-- The canonical form `lhs = V` of the statement `e` with proof `pf`, about the ring `X` or its
opposite: its cell, `V`, `V` printed, and the proof. -/
def toCanon (tmpls : Array (Name × Expr × Bool)) (X inst Xop instOp : Expr) (e pf : Expr) :
    MetaM (Option (Cell × Expr × String × Expr)) := do
  let some (_, lhs, rhs) := e.eq? | return none
  let some head := findHead? lhs | return none
  if mentionsOp Xop lhs then return none
  let cell : Cell := ⟨head, mentionsOp X lhs⟩
  let some canon := canonLhs tmpls cell X inst Xop instOp | return none
  let (V, pf) ← if ← isDefEq (← inferType lhs) (← inferType canon) then pure (rhs, pf) else do
      -- an ideal: its set of elements
      let V ← mkAppM `SetLike.coe #[rhs]
      let f ← withLocalDeclD `x (← inferType rhs) fun x => do
        mkLambdaFVars #[x] (← mkAppM `SetLike.coe #[x])
      pure (V, ← mkCongrArg f (← mkExpectedTypeHint pf e))
  unless ← isDefEq (← mkEq canon V) (← inferType pf) do return none
  return some (cell, V, ← ppValue V, pf)

/-- `pf : lhs = V'` with `op '' (op ⁻¹' W)` or `op ⁻¹' (op '' W)` for `V'`, as `lhs = W`. -/
def simplify (X : Expr) (V pf : Expr) : MetaM (Expr × Expr) := do
  if V.isAppOfArity `Set.image 4 && (V.getArg! 3).isAppOfArity `Set.preimage 4 then
    let W := (V.getArg! 3).getArg! 3
    let surj ← mkAppOptM `MulOpposite.op_surjective #[X]
    return (W, ← mkEqTrans pf (← mkAppM `Set.image_preimage_eq #[W, surj]))
  if V.isAppOfArity `Set.preimage 4 && (V.getArg! 3).isAppOfArity `Set.image 4 then
    let W := (V.getArg! 3).getArg! 3
    let inj ← mkAppOptM `MulOpposite.op_injective #[X]
    return (W, ← mkEqTrans pf (← mkAppM `Set.preimage_image_eq #[W, inj]))
  return (V, pf)

/-- The DART cell `cell` is, if any. -/
def specOf? (cell : Cell) : Option DartFactSpec :=
  dartFactSpecs.find? fun s => s.op == cell.op && s.heads.contains cell.head

/-- A local statement of a ring: its cell and its value as printed. -/
structure LocalAtom where
  cell : Cell
  str : String
  deriving Inhabited

/-- What a copy needs besides its source: an equation atom on a side, nothing, or `P_162`. -/
inductive CopyPremise where
  | atom (k : Nat) (right : Bool)
  | always
  | anti
  deriving Inhabited, BEq, Hashable

/-- A copy of a canonical value along one direction of an equation, read on one side of the ring:
its premise, the cell copied to and the value there (`simplify`d), the premise's statement at the
ring if it has one, and the proof `fun hE hs => pf` (`fun hs => pf` without a premise statement),
with `hs : lhs = V` and `pf : dstLhs = W`. -/
structure CopyOut where
  premise : CopyPremise
  dst : Cell
  W : Expr
  premTy : Option Expr
  pf : Expr
  label : String
  deriving Inhabited

/-- The copies of the canonical value `lhs = V` of `cell` at the ring `X` (`Xop` its opposite, with
instances `inst` and `instOp`) along each direction of each equation of `eqs` that has a copy
lemma, on each side of `X` the equation can be read on. -/
def copySteps (tmpls : Array (Name × Expr × Bool)) (eqs : Array VEq) (X inst Xop instOp : Expr)
    (cell : Cell) (V : Expr) : MetaM (Array CopyOut) := do
  let some lhs := canonLhs tmpls cell X inst Xop instOp | throwError "no template for {cell.head}"
  let srcTy ← mkEq lhs V
  let mut out := #[]
  for E in eqs do
    for r in [false, true] do
      let premise : Option CopyPremise := match E.premise with
        | .atom k => some (.atom k r)
        | .always _ => if r then none else some .always
        | .anti _ => if r then none else some .anti
      let some prem := premise | continue
      for (toLeft, step) in E.steps do
        let (src, dst) := if toLeft then (E.rhs, E.lhs) else (E.lhs, E.rhs)
        let (some sc, some dc) := (src.cellAt r, dst.cellAt r) | continue
        unless sc == cell do continue
        let (R', inst') := if r then (Xop, instOp) else (X, inst)
        let ty ← instantiateForall (← inferType (mkConst step)) #[R', inst', V]
        let some (_, _, V') := ty.bindingBody!.bindingBody!.eq? | continue
        -- the premise's statement at the ring, if any
        let eTy? : Option Expr ← match E.premise with
          | .atom _ => pure (some (E.pred.beta #[R', inst']))
          | .always _ => pure none
          | .anti _ => pure (some (← mkAppM ``Nonempty
              #[← mkAppOptM `RingEquiv #[X, Xop, none, none, none, none]]))
        let pfOf (hE hs : Expr) : MetaM (Expr × Expr) := do
          let hE := match E.premise with
            | .atom _ => hE
            | .always pf => mkApp2 pf X inst
            | .anti pf => mkApp3 pf X inst hE
          simplify X V' (mkAppN (mkConst step) #[R', inst', V, hE, hs])
        let (W, pf) ← withLocalDeclD `hs srcTy fun hs => do
          match eTy? with
          | some eTy => withLocalDeclD `hE eTy fun hE => do
              let (W, pf) ← pfOf hE hs
              return (W, ← mkLambdaFVars #[hE, hs] pf)
          | none => do
              let (W, pf) ← pfOf hs hs
              return (W, ← mkLambdaFVars #[hs] pf)
        out := out.push { premise := prem, dst := dc, W, premTy := eTy?, pf
                          label := E.label ++ if r then " (on the right)" else "" }
  return out

/-- A copy of local value `src` to local value `dst` of one ring, along the equation `label`. -/
structure LocalCopy where
  premise : CopyPremise
  src : Nat
  dst : Nat
  label : String
  deriving Inhabited

/-- A `@[dart_ring_fact]` of a ring, as a start of the copies: its cell and canonical value, and
its local atom if it is ring-specific. -/
structure StartFact where
  name : Name
  cell : Cell
  str : String
  atom : Option Nat
  deriving Inhabited

/-- Ring `n`'s local statements and how they come about, with the terms the tables and the
closure's input need. -/
structure RingLocals where
  atoms : Array LocalAtom := #[]
  /-- `fun p : Param => stmt`, for `RingEntry.locals`. -/
  entries : Array Expr := #[]
  /-- The ring's `@[dart_ring_fact]`s, in order, that have a canonical form. -/
  starts : Array StartFact := #[]
  /-- The ring-specific facts: the local atom and `∀ p, stmt p`'s proof. -/
  units : Array (Name × Nat × Expr) := #[]
  /-- The copies, with the proof `∀ p, E p → src p → dst p` (or `∀ p, src p → dst p`). -/
  copies : Array (LocalCopy × Expr) := #[]
  deriving Inhabited

/-- At most this many local statements per ring; more means the copies don't terminate. -/
def maxLocals : Nat := 2000

/-- Ring `ring`'s local statements: from `facts` (the ring's `@[dart_ring_fact]`s, each with
whether it is ring-specific), copied along `eqs` (`copySteps`) until no new value comes up. -/
def ringLocals (tmpls : Array (Name × Expr × Bool)) (eqs : Array VEq) (ring : DartRingEntry)
    (facts : Array (Name × Bool)) : MetaM RingLocals := do
  let c ← instZero ring.name
  let (P, s) ← if ring.family then paramOf ring.name else pure (mkConst ``PUnit [2], Level.zero)
  let U := if ring.family then mkApp (mkConst ``ULift [1, s]) P else mkConst ``PUnit [2]
  withLocalDeclD `prm P fun prm => do
  let X ← ringCarrier (if ring.family then mkApp c prm else c)
  let inst ← synthInstance (mkApp (mkConst `Ring [0]) X)
  let (Xop, instOp) ← ringOp X
  -- `e`, about `prm`, as a function of a member `p : U`
  let close (e : Expr) : MetaM Expr := withLocalDeclD `p U fun p => do
    let e := if ring.family then e.replaceFVar prm (mkApp2 (mkConst ``ULift.down [1, s]) P p) else e
    mkLambdaFVars #[p] e
  let mut out : RingLocals := {}
  let mut values : Array Expr := #[]
  -- by cell, value and the value printed (`Expr` equality ignores binder names, printing doesn't)
  let mut index : Std.HashMap (Cell × Expr × String) Nat := {}
  -- the facts
  for (name, specific) in facts do
    let fc ← instZero name
    let (e, pf) ← if ring.family then pure (← instantiateForall (← inferType fc) #[prm], mkApp fc prm)
      else pure (← inferType fc, fc)
    let some (cell, V, str, pf) ← toCanon tmpls X inst Xop instOp e pf | continue
    let mut atom := none
    if specific then
      let j ← match index[(cell, V, str)]? with
        | some j => pure j
        | none => do
          let some lhs := canonLhs tmpls cell X inst Xop instOp | continue
          unless ← lhsIs lhs (if cell.op then Xop else X) cell.head do
            throwError "{ring.name}: the local statement of {name} doesn't match its label"
          let j := out.atoms.size
          out := { out with atoms := out.atoms.push ⟨cell, str⟩,
                            entries := out.entries.push (← close (← mkEq lhs V)) }
          values := values.push V
          index := index.insert (cell, V, str) j
          pure j
      out := { out with units := out.units.push (name, j, ← close pf) }
      atom := some j
    out := { out with starts := out.starts.push ⟨name, cell, str, atom⟩ }
  -- the copies, to a fixpoint
  let mut i := 0
  while i < out.atoms.size do
    for cp in ← copySteps tmpls eqs X inst Xop instOp out.atoms[i]!.cell values[i]! do
      let wStr ← ppValue cp.W
      let j ← match index[(cp.dst, cp.W, wStr)]? with
        | some j => pure j
        | none => do
          let some dLhs := canonLhs tmpls cp.dst X inst Xop instOp
            | throwError "{ring.name}: no template for {cp.dst.head}"
          unless ← lhsIs dLhs (if cp.dst.op then Xop else X) cp.dst.head do
            throwError "{ring.name}: a local statement about {cp.dst.head} doesn't match its label"
          let j := out.atoms.size
          if j ≥ maxLocals then throwError "{ring.name}: more than {maxLocals} local values"
          out := { out with atoms := out.atoms.push ⟨cp.dst, wStr⟩,
                            entries := out.entries.push (← close (← mkEq dLhs cp.W)) }
          values := values.push cp.W
          index := index.insert (cp.dst, cp.W, wStr) j
          pure j
      out := { out with copies := out.copies.push (⟨cp.premise, i, j, cp.label⟩, ← close cp.pf) }
    i := i + 1
  return out

/-! ### Uniform values

The value statements are copied along the same equations, by the same lemmas (`copySteps`), at a
ring `R` standing for every ring. A *reading* `(k, r)` is value statement `k` on side `r` (the
right only for a statement about `R`), with its canonical cell and value at `R` (`toCanon`). A copy
of a reading to the value `W` on cell `c` lands on every reading of `c` whose value equals `W`: the
same up to `isDefEq` (for a dimension, also printed the same), or, for a subset, by `opSetCloser`
(`op '' ↑⊥ = ↑⊥`, `↑⊥ = {0}`, `op '' Set.univ = Set.univ`). It also registers a new value
statement, unless a reading of `c` prints the same: the source statement's value at `R` with `c`'s
head (`head R = I` when the value is an ideal's set and some statement about `head` has that form),
read on `c`'s side, when its reading equals `W` as above. A value that stays an ideal's set on a
head stated as a set (`nilpotents R = ↑⊥`) is registered only if the copy lands nowhere else. New
statements are read and copied in turn, until nothing new comes up; more than `maxVals` value
statements stops the run. Each copy is a rule `E ∧ S → S'` (`S → S'` along a symmetry,
`P_162 ∧ S → S'` along a dimension's anti-automorphic side move), proved from the copy lemma. -/

/-- A copy between the readings `src` and `dst` (`(k, r)`) of two value statements, with the proof
`∀ R [Ring R] [Nontrivial R], E ∧ S → S'` (`S → S'` without a premise statement). -/
structure UniformCopy where
  premise : CopyPremise
  src : Nat × Bool
  dst : Nat × Bool
  pf : Expr
  label : String
  deriving Inhabited

/-- At most this many value statements; more means the uniform copies don't terminate. -/
def maxVals : Nat := 1000

/-- A proof of the value statement `e` (`lhs = v`) from `pf`, a proof of its canonical form
(`toCanon`): `e` itself, or for an ideal `↑lhs = ↑v`. -/
def fromCanon (e pf : Expr) : MetaM Expr := do
  let some (_, lhs, rhs) := e.eq? | throwError "not an equation: {e}"
  if ← isDefEq (← inferType pf) e then return ← mkExpectedTypeHint pf e
  let iff ← mkAppOptM `SetLike.coe_set_eq #[none, none, none, lhs, rhs]
  mkExpectedTypeHint (← mkAppM ``Iff.mp #[iff, pf]) e

/-- What `uniformCopies` found. -/
structure UniformResult where
  copies : Array UniformCopy
  /-- The rounds of new value statements: statements registered from copies of the first ones are
  round 1, from copies of those round 2, and so on. -/
  rounds : Nat
  /-- The copies that land on no reading and register none (listed with `CLOSURE_DEBUG`). -/
  dropped : Nat

/-- The uniform copies along `eqs`, to a fixpoint, registering the new value statements in `reg`
(see "Uniform values" above). -/
def uniformCopies (tmpls : Array (Name × Expr × Bool)) (eqs : Array VEq) (reg : Registry) :
    MetaM UniformResult :=
  withLocalDeclD `R (mkSort Level.one) fun R =>
  withLocalDecl `inst .instImplicit (mkApp (mkConst `Ring [0]) R) fun inst =>
  withLocalDecl `nt .instImplicit (mkApp (mkConst `Nontrivial [0]) R) fun nt => do
    let (Rop, instOp) ← ringOp R
    let onSide (pred : Expr) (r : Bool) : Expr := pred.beta (if r then #[Rop, instOp] else #[R, inst])
    -- the canonical cell and value of `pred` read on side `r`
    let canonOf (pred : Expr) (aboutOp r : Bool) : MetaM (Option (Cell × Expr)) := do
      if aboutOp && r then return none
      let e := onSide pred r
      withLocalDeclD `h e fun h => do
        return (← toCanon tmpls R inst Rop instOp e h).map fun (c, V, _, _) => (c, V)
    let isDim (cell : Cell) : Bool := (tmpls.find? (·.1 == cell.head)).any (·.2.2)
    -- a proof of `W = V` for two values of `cell`, if they are equal (see above)
    let mut eqCache : Std.HashMap (Expr × Expr) (Option Expr) := {}
    let equal (cell : Cell) (W V : Expr) : MetaM (Option Expr) := do
      if isDim cell then
        unless (← ppValue W) == (← ppValue V) && (← isDefEq W V) do return none
        return some (← mkExpectedTypeHint (← mkEqRefl W) (← mkEq W V))
      if ← isDefEq W V then return some (← mkExpectedTypeHint (← mkEqRefl W) (← mkEq W V))
      let goal ← mkForallFVars #[R, inst] (← mkEq W V)
      return (← proveByTactic goal opSetCloser).map (mkApp2 · R inst)
    -- the readings of each cell: statement, side, value
    let mut byCell : Std.HashMap Cell (Array (Nat × Bool × Expr)) := {}
    -- the readings to copy, with the round their statement came up in
    let mut queue : Array (Nat × Bool × Cell × Expr × Nat) := #[]
    let mut nRead := 0
    let mut round := 0
    let mut rounds := 0
    let mut dropped := 0
    let mut copies : Array UniformCopy := #[]
    let mut seen : Std.HashSet (CopyPremise × (Nat × Bool) × (Nat × Bool)) := {}
    let mut i := 0
    while true do
      -- read the statements not read yet
      while nRead < (← reg.get).size do
        let q := (← reg.get)[nRead]!
        unless q.isEq do
          for r in [false, true] do
            if let some (c, V) ← canonOf q.pred q.aboutOp r then
              byCell := byCell.insert c ((byCell.getD c #[]).push (nRead, r, V))
              queue := queue.push (nRead, r, c, V, round)
        nRead := nRead + 1
      let some (k, r, cell, V, rd) := queue[i]? | break
      i := i + 1
      rounds := max rounds rd
      round := rd + 1
      let q := (← reg.get)[k]!
      for cp in ← copySteps tmpls eqs R inst Rop instOp cell V do
        let mut targets : Array (Nat × Bool × Expr) := #[]
        for (k', r', V') in byCell.getD cp.dst #[] do
          let key := (cp.W, V')
          let pf? ← match eqCache[key]? with
            | some pf? => pure pf?
            | none => do
              let pf? ← equal cp.dst cp.W V'
              eqCache := eqCache.insert key pf?
              pure pf?
          if let some pf := pf? then targets := targets.push (k', r', pf)
        -- the source's value at `R` with the target's head, read on the target's side: a new
        -- value statement unless a reading of the target cell already states it
        let mut new? : Option (Expr × Expr) := none
        if let some (_, Vr) ← (if q.aboutOp then pure none else canonOf q.pred false false) then
          let mut e? : Option Expr := none
          if Vr.isAppOfArity `SetLike.coe 4 then
            let I := Vr.appArg!
            for p in ← reg.get do
              unless p.head == cp.dst.head && !p.aboutOp && !p.isEq do continue
              let some (_, lhs, _) := (onSide p.pred false).eq? | continue
              if ← isDefEq (← inferType lhs) (← inferType I) then
                e? := some (← mkEq lhs I)
                break
          if e?.isNone then
            if let some lhs := canonLhs tmpls ⟨cp.dst.head, false⟩ R inst Rop instOp then
              if ← isDefEq (← inferType lhs) (← inferType Vr) then e? := some (← mkEq lhs Vr)
          if let some e := e? then
            if let some (c', V'') ← canonOf (← mkLambdaFVars #[R, inst] e) false cp.dst.op then
              if c' == cp.dst then
                let str ← ppValue V''
                let mut stated := false
                for (_, _, V') in byCell.getD cp.dst #[] do
                  if (← ppValue V') == str && (← isDefEq V' V'') then stated := true; break
                -- an ideal's set on a head stated as a set (`↑⊥` for `{0}`) only if nothing else
                -- states the copy
                let coerced := (e.getArg! 2).isAppOfArity `SetLike.coe 4
                unless stated || (coerced && !targets.isEmpty) do
                  if let some pf ← equal cp.dst cp.W V'' then new? := some (e, pf)
        if let some (e, pf) := new? then
          if (← reg.get).size ≥ maxVals then
            throwError "more than {maxVals} value statements: the uniform copies don't terminate"
          let k' ← register reg R inst e false
          targets := targets.push (k', cp.dst.op, pf)
          -- read it now, so that later copies land on it
          let p := (← reg.get)[k']!
          for r' in [false, true] do
            if let some (c, V) ← canonOf p.pred false r' then
              byCell := byCell.insert c ((byCell.getD c #[]).push (k', r', V))
              queue := queue.push (k', r', c, V, round)
          nRead := k' + 1
        if targets.isEmpty then
          dropped := dropped + 1
          if (← IO.getEnv "CLOSURE_DEBUG").isSome then
            IO.eprintln s!"  no value statement for the copy of ({k}, {r}) to {cp.dst.head} \
              (op {cp.dst.op}) along {cp.label}: {← ppValue cp.W}"
        for (k', r', hEq) in targets do
          if (k', r') == (k, r) || seen.contains (cp.premise, (k, r), (k', r')) then continue
          seen := seen.insert (cp.premise, (k, r), (k', r'))
          let srcE := onSide q.pred r
          let dstE := onSide (← reg.get)[k']!.pred r'
          let hTy ← match cp.premTy with
            | some p => pure (mkAnd p srcE)
            | none => pure srcE
          let pf ← withLocalDeclD `h hTy fun hh => do
            let (hE?, hs) ← match cp.premTy with
              | some _ => pure (some (← mkAppM ``And.left #[hh]), ← mkAppM ``And.right #[hh])
              | none => pure (none, hh)
            let some (_, _, _, hc) ← toCanon tmpls R inst Rop instOp srcE hs
              | throwError "value statement {k} has no canonical form"
            let step := match hE? with
              | some hE => cp.pf.beta #[hE, hc]
              | none => cp.pf.beta #[hc]
            let pf ← fromCanon dstE (← mkEqTrans step hEq)
            mkLambdaFVars #[R, inst, nt, hh] pf
          copies := copies.push { premise := cp.premise, src := (k, r), dst := (k', r'), pf
                                  label := cp.label }
    return { copies, rounds, dropped }

/-! ### Everything -/

/-- What a run produced, for the JSON output. -/
structure Output where
  ringNames : Array Name
  propNames : Array Name
  /-- The value statements, atom `propNames.size + k` being `vals[k]`. -/
  vals : Array ValPred
  /-- The two sides of each value statement, as `valueSides` reads them. -/
  valSides : Array ValueSides
  /-- The declarations the closure doesn't cover. -/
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
  /-- Each value statement's canonical cell and value, read on the left and on the right. -/
  uniformCanon : Array (Option (Cell × String) × Option (Cell × String))
  /-- The atoms below this are properties and value statements; local atom `j` is `nAtoms + j`. -/
  nAtoms : Nat
  /-- Each ring's local statements and its `@[dart_ring_fact]`s (`atoms`, `starts`). -/
  locals : Array RingLocals
  /-- The ring behind each group of `input.ringSchemas`, and each ring schema's copy. -/
  ringRuleNames : Array Name
  ringCopies : Array (Array (Nat × LocalCopy))
  /-- The meta-properties the tagged ones give along `mpImplications` and no tag states, each
  after its hypotheses, with the lemma and the `k` of its hypotheses; each is the theorem
  `mpForwardName`. -/
  mpForward : Array (MPKey × Name × List Nat)

/-- The theorem `DartClosure.mpForward.MP_<k>.<prop>` proving the derived meta-property `MP_<k>`
of `prop`. -/
def mpForwardName (k : Nat) (prop : Name) : Name :=
  `DartClosure.mpForward ++ Name.mkSimple s!"MP_{k}" ++ Name.mkSimple (lastStr prop)

/-- The number of passes the closure may make; it stops as soon as one changes nothing. -/
def fuel : Nat := 10000

/-- The closure keeps its first assignment. Reject a state that visibly conflicts with an input
or that still has work after the fuel budget. -/
def checkState (inp : Input) (st : DartLean.Closure.State) (rings units rules ringRules links : Array Name) :
    CoreM Unit := do
  for (group, g) in inp.units.zipIdx do
    for (f, v) in group do
      unless st[f]? == some v do
        throwError "closure unit conflict in {units[g]!}: {repr f} should be {v}"
  let checkSchema (n : Nat) (s : Schema) (name : Name) : CoreM Unit := do
    if s.all (fun l => DartLean.Closure.litVal st n l == some false) then
      throwError "closure schema conflict at {rings[n]!} in {name}: {repr s}"
  for n in [0:inp.nRings] do
    for (group, g) in inp.schemas.zipIdx do
      for s in group do checkSchema n s rules[g]!
  for (group, g) in inp.ringSchemas.zipIdx do
    for (n, s) in group do checkSchema n s ringRules[g]!
  let mps := inp.mps.flatten
  for (group, g) in inp.links.zipIdx do
    for lk in group do
      for (kind, m) in mps do
        if kind == lk.kind then
          for r in [false, true] do
            if st[(⟨lk.src, m, r⟩ : PropertyFact)]? == some lk.value &&
                st[(⟨lk.dst, m, r⟩ : PropertyFact)]? == some !lk.value then
              throwError "closure link conflict in {links[g]!} at {rings[lk.dst]!} (atom {m}, right={r})"
  unless (DartLean.Closure.pass inp st).size == st.size do
    throwError "closure ran out of fuel before reaching a fixed point"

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
  let skip (decl : Name) (reason : String) : MetaM Unit := skips.modify (·.push ⟨decl.toString, reason⟩)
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
  -- each ring's facts, and whether each is ring-specific (no value statement matches it)
  let mut ringFacts : Array (Array (Name × Bool)) := rings.map fun _ => #[]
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
    | some (k, r, lam) =>
      factAtoms := factAtoms.push (n, k, r, lam, f.name)
      ringFacts := ringFacts.modify n (·.push (f.name, false))
    | none => ringFacts := ringFacts.modify n (·.push (f.name, true))
  progress s!"{(← reg.get).size} value statements registered, {factAtoms.size} subset/dimension \
    facts read"
  -- the equations, then the value statements' copies along them, to a fixpoint
  let tmpls ← templates
  let eqs ← equations tmpls (← reg.get)
  let nBefore := (← reg.get).size
  let uni ← uniformCopies tmpls eqs reg
  let vals ← reg.get
  progress s!"{eqs.size} equations; {uni.copies.size} value copies, registering \
    {vals.size - nBefore} value statements in {uni.rounds} rounds ({uni.dropped} copies landing on \
    no value statement)"
  if (← IO.getEnv "CLOSURE_DEBUG").isSome then
    for q in vals do IO.eprintln s!"  {q.head} aboutOp={q.aboutOp} eq={q.isEq} = {q.value}"
    for E in eqs do IO.eprintln s!"  equation {E.label}: {E.steps.size} copy lemmas"
    for u in uni.copies do IO.eprintln s!"  copy {u.src} → {u.dst} along {u.label}"
  for h : k in [0:vals.size] do
    if let some err ← valueLabelError? vals[k] then
      throwError "value statement {k} ({vals[k].head} = {vals[k].value}) doesn't say what its \
        label prints: {err}"
  let valSides ← vals.mapM valueSides
  let nAtoms := nProps + vals.size
  -- local statements: the ring-specific facts and their copies along the equations
  let mut locals : Array RingLocals := #[]
  for h : n in [0:rings.size] do
    locals := locals.push (← withRingNamespaces rings[n].name <|
      ringLocals tmpls eqs rings[n] ringFacts[n]!)
  progress s!"{locals.foldl (· + ·.atoms.size) 0} local values, \
    {locals.foldl (· + ·.copies.size) 0} copies"
  -- each value statement's canonical cell and value, read on the left and on the right
  let uniformCanon ← vals.mapM fun q => do
    if q.isEq then return (none, none)
    withLocalDeclD `R (mkSort Level.one) fun R =>
    withLocalDecl `inst .instImplicit (mkApp (mkConst `Ring [0]) R) fun inst => do
      let (Rop, instOp) ← ringOp R
      let read (r : Bool) : MetaM (Option (Cell × String)) := do
        if q.aboutOp && r then return none
        let e := q.pred.beta (if r then #[Rop, instOp] else #[R, inst])
        withLocalDeclD `h e fun h => do
          return (← toCanon tmpls R inst Rop instOp e h).map fun (c, _, str, _) => (c, str)
      return (← read false, ← read true)
  -- tables
  let rpTy := mkConst `DartLean.RingProperty [0]
  let predTy := thy "Pred"
  let propExprs ← props.mapM fun p => do
    let c ← instZero p.name
    return if p.symmetric then mkApp (mkConst `DartLean.SymmetricRingProperty.toRingProperty [0]) c else c
  let mut ringExprs := #[]
  for h : n in [0:rings.size] do
    ringExprs := ringExprs.push (← ringEntry rings[n] locals[n]!.entries)
  let tablesVal := mkAppN (thy "Tables.mk") #[buildTree (thy "RingEntry") 2 ringExprs 0 0,
    buildTree rpTy 1 propExprs 0 0, natE nProps, buildTree predTy 1 (vals.map (·.pred)) 0 0,
    natE vals.size]
  addDecl (.defnDecl (mkDefinitionValEx `DartClosure.tables [] (thy "Tables") tablesVal .abbrev
    .safe [`DartClosure.tables]))
  progress "tables built"
  checkLabels rings (props.map (·.name)) vals (locals.map (·.entries))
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
      | throwError "{f.name}: unknown ring or property"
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
  for h : n in [0:rings.size] do
    for (name, j, lam) in locals[n]!.units do
      unitItems := unitItems.modify n (·.push
        (mkProdE pfTy boolTy (pfE n (nAtoms + j) false) (boolE true),
          mkApp5 (thy "Tables.holds_true") tablesE (natE n) (natE (nAtoms + j)) (boolE false) lam,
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
  let unitNames := rings.map (·.name)
  let unitGroups ← checkedGroups <| rings.mapIdx fun n r =>
    (`DartClosure.units ++ r.name, pairTy, unitP, unitItems[n]!)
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
      MetaM (Expr × Expr) := do
    -- a rule is about every ring: its formulas mention no local atom
    for m? in fmlAtoms H ++ fmlAtoms C do
      let some m := m? | throwError "rule {name}: an atom that isn't a numeral"
      unless m < nAtoms do
        throwError "rule {name} mentions atom {m}, a ring's local atom (those start at {nAtoms}); \
          a rule is about every ring, so its formulas must stay below {nAtoms}"
    let ruleTy := mkApp4 (thy "Tables.Rule") tablesE H C (boolE iff)
    if let some err ← tryThm name ruleTy pf then
      throwError "the kernel rejected the rule {name}: {err}"
    ruleNames.modify (·.push name)
    let ss := mkApp5 (mkConst ``ruleSchemas) (natE nProps) invE H C (boolE iff)
    -- the formulas mention no local atom, by evaluation
    let hb := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
    let ssPf := mkAppN (thy "Tables.ruleSchemas_valid")
      #[tablesE, invE, mkConst `DartClosure.opOp_inv, H, C, boolE iff, hb, mkConst name]
    if anti then
      return (mkApp3 (mkConst ``withAnti) (natE iA) (natE nProps) ss,
        mkAppN (thy "Tables.withAnti_valid") #[tablesE, natE iA, ltPf iA,
          mkConst `DartClosure.P_162_eq, ss, ssPf])
    return (ss, ssPf)
  let mut schemaGroups := #[]
  for (t, res) in parsed do
    match res with
    | .error err => skip t err
    | .ok (H, C, iff, pf) =>
      schemaGroups := schemaGroups.push (← ruleGroup (`DartClosure.rule ++ t) H C iff pf (anti := true))
  let atomE (m : Nat) (r : Bool) := mkApp2 (mkConst ``Fml.atom) (natE m) (boolE r)
  for h : m in [0:props.size] do
    let reflE := mkApp2 (mkConst ``Eq.refl [2]) rpTy (propE m)
    if props[m].symmetric then
      let pf := mkAppN (thy "Tables.rule_symm") #[tablesE, natE m, ltPf m, ← instZero props[m].name, reflE]
      schemaGroups := schemaGroups.push
        (← ruleGroup (`DartClosure.symm ++ props[m].name) (atomE m false) (atomE m true) true pf)
  for h : m in [0:props.size] do
    unless props[m].symmetric do
      let pf := mkAppN (thy "Tables.rule_anti")
        #[tablesE, natE iA, ltPf iA, mkConst `DartClosure.P_162_eq, natE m, ltPf m]
      let H := mkApp2 (mkConst ``Fml.and) (atomE iA false) (atomE m false)
      schemaGroups := schemaGroups.push
        (← ruleGroup (`DartClosure.anti ++ props[m].name) H (atomE m true) false pf)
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
    schemaGroups := schemaGroups.push
      (← ruleGroup (`DartClosure.comm ++ props[m].name) (atomE m false) (atomE i₁ false) false pf)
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
      schemaGroups := schemaGroups.push
        (← ruleGroup ((`DartClosure.excl).appendIndexAfter i |>.appendIndexAfter j) H C false pf)
      excl := excl + 1
  -- the value statements' copies along the equations, the symmetries included
  for h : c in [0:uni.copies.size] do
    let u := uni.copies[c]
    let S := atomE (nProps + u.src.1) u.src.2
    let (kind, H) := match u.premise with
      | .atom k r => ("copy", mkApp2 (mkConst ``Fml.and) (atomE (nProps + k) r) S)
      | .always => ("valSymm", S)
      | .anti => ("valAnti", mkApp2 (mkConst ``Fml.and) (atomE iA false) S)
    let name := (`DartClosure ++ .mkSimple kind).appendIndexAfter c
    schemaGroups := schemaGroups.push
      (← ruleGroup name H (atomE (nProps + u.dst.1) u.dst.2) false u.pf)
  progress s!"{excl} value exclusions, {uni.copies.size} value copies"
  progress "rules checked"
  -- ring schemas: the copies of local values, one group per ring
  let slitE (m : Nat) (r pos : Bool) : Expr :=
    mkApp3 (mkConst ``SLit.mk) (natE m) (boolE r) (boolE pos)
  let slitTy := mkConst ``SLit
  let schemaTy := mkApp (mkConst ``List [0]) slitTy
  let rsTy := mkApp2 (mkConst ``Prod [0, 0]) natTy schemaTy
  let rsP : Expr := .lam `x rsTy (mkApp3 (thy "Interp.RingSchemaValid" [1]) interpE
    (mkApp3 (mkConst ``Prod.fst [0, 0]) natTy schemaTy (.bvar 0))
    (mkApp3 (mkConst ``Prod.snd [0, 0]) natTy schemaTy (.bvar 0))) .default
  let mut ringSchemaItems := #[]
  let mut ringRuleNames : Array Name := #[]
  let mut ringCopies : Array (Array (Nat × LocalCopy)) := #[]
  for h : n in [0:rings.size] do
    let cps := locals[n]!.copies
    if cps.isEmpty then continue
    let items ← cps.mapM fun (c, hpf) => do
      let src := slitE (nAtoms + c.src) false false
      let dst := slitE (nAtoms + c.dst) false true
      let (lits, pf) := match c.premise with
        | .always => ([src, dst], mkAppN (thy "Tables.ringSchema_imp")
            #[tablesE, natE n, natE (nAtoms + c.src), natE (nAtoms + c.dst), boolE false,
              boolE false, hpf])
        | .atom k r => ([slitE (nProps + k) r false, src, dst],
            mkAppN (thy "Tables.ringSchema_imp₂") #[tablesE, natE n, natE (nProps + k),
              natE (nAtoms + c.src), natE (nAtoms + c.dst), boolE r, boolE false, boolE false, hpf])
        | .anti => ([slitE iA false false, src, dst], mkAppN (thy "Tables.ringSchema_imp₂")
            #[tablesE, natE n, natE iA, natE (nAtoms + c.src), natE (nAtoms + c.dst),
              boolE false, boolE false, boolE false, hpf])
      let schema := lits.foldr (fun l acc => mkApp3 (mkConst ``List.cons [0]) slitTy l acc)
        (mkApp (mkConst ``List.nil [0]) slitTy)
      return (mkProdE natTy schemaTy (natE n) schema, pf, s!"{rings[n].name}: copy along {c.label}")
    ringSchemaItems := ringSchemaItems.push (`DartClosure.ringRules ++ rings[n].name, rsTy, rsP, items)
    ringRuleNames := ringRuleNames.push rings[n].name
    ringCopies := ringCopies.push (cps.map fun (c, _) => (n, c))
  let ringSchemaGroups ← checkedGroups ringSchemaItems
  progress s!"{ringCopies.foldl (· + ·.size) 0} ring schemas checked"
  -- relations
  let linkTy := mkConst ``Link
  let linkP : Expr := .lam `lk linkTy (mkApp2 (thy "Interp.LinkValid" [1]) interpE (.bvar 0)) .default
  let mut linkGroups := #[]
  let mut linkNames : Array Name := #[]
  let mut links : Array (Link × Name × Expr) := #[]
  for e in ← extractDartRingRelations do
    let some k := relKindOf e.relationType
      | skip e.name s!"the closure has no relation kind for {e.relationType}"
    let (some a, some b) := (ringIdx.find? e.first, ringIdx.find? e.second)
      | throwError "{e.name}: unknown ring"
    let kE := relKindE k
    let try1 (name : Name) (has : Bool) : MetaM (Option Expr) := do
      let ty := mkAppN (thy (if has then "Tables.RelHas" else "Tables.RelLacks")) #[tablesE, kE, natE a, natE b]
      let pf ← try relProof rings e k a b has
        catch err => throwError "{name}: can't build the relation's proof: {err.toMessageData}"
      if let some err ← tryThm name ty pf then
        throwError "the kernel rejected {name}: {err}"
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
    linkGroups := linkGroups.push (← checkedGroup (`DartClosure.links ++ e.name) linkTy linkP items)
    linkNames := linkNames.push e.name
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
  -- `(MP_k, m)` with a proof of `MP_k P_m` and its label
  let mut mpProofs : Std.HashMap MPKey (Expr × String) := {}
  -- the input's, in order: the tagged ones, then the derived ones
  let mut mpList : Array (MPKey × Expr × String) := #[]
  for e in ← extractDartMetaProperties do
    unless e.holds do continue
    let (some k, some m) := (mpNumOf? e.metaPropName, propIdx.find? e.propName) | continue
    mpProofs := mpProofs.insert (k, m) (← instZero e.name, e.name.toString)
    mpList := mpList.push ((k, m), ← instZero e.name, e.name.toString)
  -- those the tagged ones give, each a kernel-checked theorem, after its hypotheses
  let mpForward := forwardMPs (mpProofs.toArray.map (·.1))
  let mut axMemo : NameMap NameSet := {}
  for ((k, m), lem, hyps) in mpForward do
    let P ← propAsRP props[m]!.name
    let name := mpForwardName k props[m]!.name
    let some mpF ← elabClosed s!"fun P : DartLean.RingProperty.\{0} => DartLean.MP_{k}.\{0} P"
      | throwError "can't elaborate MP_{k}"
    let ty := mpF.beta #[P]
    let mut args := #[]
    for j in hyps do
      let some (pf, _) := mpProofs[(j, m)]? | throwError "MP_{j} {props[m]!.name} has no proof"
      args := args.push pf
    let val := mkAppN (mkApp (← instZero lem) P) args
    if let some err ← tryThm name ty val then
      throwError "the kernel rejected the derived meta-property {name}: {err}"
    let (axs, memo') ← (axiomsMemo name).run axMemo
    axMemo := memo'
    let bad := axs.toArray.filter (!stdAxioms.contains ·)
    unless bad.isEmpty do throwError "the derived meta-property {name} uses the axioms {bad}"
    mpProofs := mpProofs.insert (k, m) (mkConst name, name.toString)
    mpList := mpList.push ((k, m), mkConst name, name.toString)
  for ((k, m), proof, label) in mpList do
    let some rk := mpKindOf (Name.mkSimple s!"MP_{k}") | continue
    let some i := kinds.idxOf? rk | continue
    let pf := mkApp4 (mkConst ``And.intro) (mkApp4 (mkConst ``LT.lt [0]) (mkConst ``Nat)
      (mkConst ``instLTNat) (natE m) nPropsE) (← inferType proof) (ltPf m) proof
    mpItems := mpItems.modify i (·.push
      (mkProdE kindTy natTy (relKindE rk) (natE m), pf, label))
  let mut mpGroups := #[]
  for h : i in [0:kinds.size] do
    mpGroups := mpGroups.push
      (← checkedGroup ((`DartClosure.mps).appendIndexAfter i) kmTy mpP mpItems[i]!)
  progress "meta-properties checked"
  -- the input, its validity, and soundness
  let outer (α P : Expr) (groups : Array (Expr × Expr)) : Expr × Expr :=
    mkForallMem (mkApp (mkConst ``List [0]) α) (.lam `g (mkApp (mkConst ``List [0]) α)
      (memStmt α P (.bvar 0)) .default) groups.toList
  let (unitsL, unitsPf) := outer pairTy unitP unitGroups
  let schemaTy := mkApp (mkConst ``List [0]) (mkConst ``SLit)
  let schemaP : Expr := .lam `s schemaTy (mkApp2 (thy "Interp.SchemaValid" [1]) interpE (.bvar 0)) .default
  let (schemasL, schemasPf) := outer schemaTy schemaP schemaGroups
  let (ringSchemasL, ringSchemasPf) := outer rsTy rsP ringSchemaGroups
  let (linksL, linksPf) := outer linkTy linkP linkGroups
  let (mpsL, mpsPf) := outer kmTy mpP mpGroups
  let inputVal := mkAppN (mkConst ``Input.mk)
    #[natE rings.size, unitsL, schemasL, ringSchemasL, linksL, mpsL]
  addAndCompile (.defnDecl (mkDefinitionValEx `DartClosure.input [] (mkConst ``Input) inputVal
    .abbrev .safe [`DartClosure.input]))
  let inputC := mkConst `DartClosure.input
  let valid := mkAppN (mkConst `DartLean.Closure.Input.Valid.mk [1])
    #[interpE, inputC, unitsPf, schemasPf, ringSchemasPf, linksPf, mpsPf]
  if let some err ← tryThm `DartClosure.valid (← inferType valid) valid then
    throwError "DartClosure.valid rejected: {err}"
  let soundPf := mkAppN (mkConst `DartLean.Closure.closure_sound [1])
    #[interpE, inputC, mkConst `DartClosure.valid, natE fuel]
  if let some err ← tryThm `DartClosure.sound (← inferType soundPf) soundPf then
    throwError "DartClosure.sound rejected: {err}"
  let axioms ← collectAxioms `DartClosure.sound
  let bad := axioms.filter (!stdAxioms.contains ·)
  unless bad.isEmpty do throwError "DartClosure.sound uses the axioms {bad}"
  progress s!"DartClosure.sound checked, axioms {axioms}"
  let state ← evalExpr DartLean.Closure.State (mkConst ``DartLean.Closure.State) (mkApp2 (mkConst ``closure) inputC (natE fuel))
  -- the same closure, recording why each fact is decided
  let input ← evalExpr Input (mkConst ``Input) inputC
  let ruleNames ← ruleNames.get
  unless input.schemas.length == ruleNames.size && input.links.length == linkNames.size &&
      input.units.length == unitNames.size && input.ringSchemas.length == ringRuleNames.size &&
      input.ringSchemas.length == ringCopies.size &&
      (input.ringSchemas.zip ringCopies.toList).all (fun (g, c) => g.length == c.size) do
    throwError "group names don't line up with the closure's input"
  checkState input state (rings.map (·.name)) unitNames ruleNames ringRuleNames linkNames
  let trace := Trace.closure input fuel
  unless Trace.agrees trace state do
    throwError "the traced closure disagrees with DartLean.Closure.closure"
  progress "closure traced"
  return { ringNames := rings.map (·.name)
           propNames := props.map (·.name)
           vals, valSides, uniformCanon
           skips := ← skips.get, state, links, input, unitNames, ruleNames, linkNames, trace
           families := rings.map (·.family), nAtoms
           locals := locals.map fun l => { l with entries := #[], units := #[], copies := #[] }
           ringRuleNames, ringCopies, mpForward }

end ComputeClosure
