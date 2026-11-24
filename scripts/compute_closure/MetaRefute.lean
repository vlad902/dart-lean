import Lean
import DartLean.Attributes
import compute_closure.Elab
import compute_closure.MetaImplications

/-!
# Meta-property refutations from the closure

A relation of kind `k` from `A` to `B` (`A SUBRING_OF B`, …) together with a property `P` that `B`
has and `A` lacks, on one side, refutes `P`'s meta-property for `k` (`MP_3` for subrings, …): that
meta-property would move `P` from `B` to `A`. Every link of the closure's input is such a relation,
so a link whose source has the value it moves while its target has the other one gives a
refutation, read off the closure's output.

An image or polynomial-ring relation over a commutative ring `B` also refutes `MP_15` (finitely
generated commutative algebras): a quotient of `B`, and `B[X]`, are finitely generated commutative
`B`-algebras (`ImageOf.not_MP_15`, `PolynomialRingOf.not_MP_15`). Such a refutation has the same
`relation` reason as the `MP_4`/`MP_12` one.

Refutations then spread backwards along the implications between meta-properties in
`mpImplications` (`MetaImplications.lean`; `MP_16 P → MP_4 P` turns `¬ MP_4 P` into
`¬ MP_16 P`; an implication with two hypotheses refutes one of them when the other holds). Each
entry is checked against its lemma's statement (`checkImplications`).

The same implications run forwards: the meta-properties that hold are the tagged
`@[dart_metaproperty]` ones and those they give (`forwardMPs`), which `ComputeClosure.run` adds as
the kernel-checked theorems `DartClosure.mpForward.*` and puts into the closure's input. They are
what a backwards step may use as its other hypotheses, and a refutation of one of them is a
contradiction. `derivableMPs` picks the tagged ones the others give, all deletable together.

The search is computed; each refutation it finds is then kernel-checked (see "Kernel checks"
below), so a refutation trusts only the closure's evaluated lookups. A refutation the kernel
rejects stops the run.
-/

open Lean Meta DartLean DartLean.Closure

namespace ComputeClosure

/-- Fails unless every lemma of `mpImplications` states the implication its entry claims. -/
def checkImplications : MetaM Unit := do
  for (lem, hyps, c) in mpImplications do
    let mp (k : Nat) := s!"DartLean.MP_{k}.\{0} P"
    let stmt := s!"∀ P : DartLean.RingProperty.\{0}, " ++
      String.join (hyps.map fun h => mp h ++ " → ") ++ mp c
    let some e ← elabClosed stmt | throwError "can't elaborate {stmt}"
    unless (← getEnv).contains lem do throwError "implication lemma {lem} not found"
    unless ← isDefEq (← inferType (← instZero lem)) e do
      throwError "{lem} doesn't state {stmt}"

/-- The `k` of the meta-property moving properties along relations of kind `k`. -/
def mpNumOfKind : RelKind → Nat
  | .morita => 1 | .matrix => 2 | .subring => 3 | .image => 4 | .corner => 7 | .fullCorner => 8
  | .localization => 9 | .polynomial => 12 | .powerSeries => 14
  | .completion => 13 | .center => 10

/-- Why the closure refutes a meta-property of a property. -/
inductive MPReason where
  /-- The relation `decl` relates ring `lacks` to ring `has` (in the meta-property's direction),
  and the property holds of `has` but not of `lacks`, on side `right`. `viaHas` and `pf`: the
  link's proof, of `Tables.RelHas kind lacks has` if `viaHas`, else of `Tables.RelLacks kind lacks
  has`. -/
  | relation (decl : Name) (has lacks : Nat) (right : Bool) (kind : RelKind) (viaHas : Bool)
      (pf : Expr)
  /-- `lemma` proves `MP_<hyps…> P → MP_<via> P`; `¬ MP_<via> P` (the conclusion) is known and
  the other hypotheses hold (tagged, or derived forwards), so the remaining hypothesis fails. -/
  | implication (lemma : Name) (via : Nat)
  /-- A tagged refutation contradicts a positive meta-property. -/
  | stated (decl : Name)

/-- The refutations the links give: for each, the first link and side found. `comm` is the
property index of `P_1` (commutative), if any. -/
def relationRefutations (links : Array (Link × Name × Expr)) (state : DartLean.Closure.State) (nProps : Nat)
    (comm : Option Nat) : Std.HashMap MPKey MPReason := Id.run do
  let mut out := {}
  for (lk, decl, pf) in links do
    let (has, lacks) := if lk.value then (lk.src, lk.dst) else (lk.dst, lk.src)
    -- a quotient of, or the polynomial ring over, a commutative ring is a finitely generated
    -- commutative algebra over it
    let fg := (lk.kind == .image || lk.kind == .polynomial) &&
      comm.any fun c => state[(⟨has, c, false⟩ : PropertyFact)]? == some true
    for m in [0:nProps] do
      for r in [false, true] do
        if state[(⟨lk.src, m, r⟩ : PropertyFact)]? == some lk.value &&
            state[(⟨lk.dst, m, r⟩ : PropertyFact)]? == some !lk.value then
          for k in if fg then [mpNumOfKind lk.kind, 15] else [mpNumOfKind lk.kind] do
            unless out.contains (k, m) do
              out := out.insert (k, m) (.relation decl has lacks r lk.kind lk.value pf)
  return out

/-- Spreads the refutations `known` (with reasons) and `others` (without) backwards along
`mpImplications`, given the meta-properties `holds` (tagged or derived). Returns `known` with every new
refutation added. -/
def spreadRefutations (known : Std.HashMap MPKey MPReason) (others : Std.HashSet MPKey)
    (holds : Std.HashSet MPKey) (nProps : Nat) : Std.HashMap MPKey MPReason := Id.run do
  let mut out := known
  let refuted (out : Std.HashMap MPKey MPReason) (key : MPKey) := out.contains key || others.contains key
  let mut changed := true
  while changed do
    changed := false
    for (lem, hyps, c) in mpImplications do
      for m in [0:nProps] do
        unless refuted out (c, m) do continue
        for h in hyps do
          if refuted out (h, m) then continue
          let rest := hyps.erase h
          if rest.all fun j => holds.contains (j, m) then
            out := out.insert (h, m) (.implication lem c)
            changed := true
  return out

/-- The meta-property refutations, as the closure's JSON output needs them. -/
structure MPRefutations where
  /-- Every refutation not stated by a `@[dart_metaproperty]` declaration, with its reason. -/
  derived : Array (MPKey × MPReason)
  /-- The stated refutations the links and implications give without any stated refutation. -/
  redundant : Array Name
  /-- Derived refutations of a tagged or forward-derived `MP_<k> P`. -/
  contradictions : Array (MPKey × MPReason)

/-- The meta-property refutations from the closure's output `state`, its `links`, and the
`@[dart_metaproperty]` declarations of the environment, with `forward` the meta-properties the
tagged ones give (`Output.mpForward`). -/
def computeRefutations (env : Environment) (propNames : Array Name) (links : Array (Link × Name × Expr))
    (state : DartLean.Closure.State) (forward : Array (MPKey × Name × List Nat))
    (checkedNegatives : Std.HashSet Name) :
    MPRefutations := Id.run do
  let nProps := propNames.size
  let propIdx : NameMap Nat :=
    (propNames.foldl (init := (({} : NameMap Nat), 0)) fun (m, i) p => (m.insert p i, i + 1)).1
  let mut holds : Std.HashSet MPKey := {}
  let mut stated : Std.HashMap MPKey Name := {}
  for e in dartMetaPropertyExtension.getState env do
    let (some k, some m) := (mpNumOf? e.metaPropName, propIdx.find? e.propName) | continue
    if e.holds then holds := holds.insert (k, m)
    else if checkedNegatives.contains e.name then stated := stated.insert (k, m) e.name
  for (key, _) in forward do holds := holds.insert key
  let statedKeys : Std.HashSet MPKey := stated.fold (init := {}) fun s key _ => s.insert key
  let fromLinks := relationRefutations links state nProps (propIdx.find? `DartLean.P_1)
  -- without any stated refutation: which stated ones the closure would give anyway
  let alone := spreadRefutations fromLinks {} holds nProps
  let redundant := (stated.toArray.filter fun (key, _) => alone.contains key).map (·.2)
  let all := spreadRefutations fromLinks statedKeys holds nProps
  let derived := all.toArray.filter fun (key, _) => !statedKeys.contains key
  let lt (a b : MPKey × MPReason) := a.1.2 < b.1.2 || (a.1.2 == b.1.2 && a.1.1 < b.1.1)
  let contradictions := stated.fold (fun acc key name => acc.insertIfNew key (.stated name)) all
  return { derived := derived.qsort lt
           redundant := redundant.qsort (·.toString < ·.toString)
           contradictions := (contradictions.toArray.filter fun (key, _) => holds.contains key).qsort lt }

/-- A derived refutation as a `metaproperties` entry of the closure's JSON output. -/
def MPRefutations.entryJson (ringNames propNames : Array Name) (key : MPKey) (r : MPReason) :
    Json :=
  let mpName (k : Nat) : String := s!"DartLean.MP_{k}"
  let reason := match r with
    | .relation decl has lacks right .. => Json.mkObj [
        ("relation", toJson decl.toString),
        ("has", toJson ringNames[has]!.toString),
        ("lacks", toJson ringNames[lacks]!.toString),
        ("side", toJson (if right then "right" else "left"))]
    | .stated decl => Json.mkObj [("declaration", toJson decl.toString)]
    | .implication lem via => Json.mkObj [
        ("lemma", toJson lem.toString),
        ("via", toJson (mpName via))]
  Json.mkObj [
    ("metaprop", toJson (mpName key.1)),
    ("prop", toJson propNames[key.2]!.toString),
    ("holds", toJson false),
    ("source", toJson "closure"),
    ("reason", reason)]

/-- A meta-property the tagged ones give (`Output.mpForward`) as a `metaproperties` entry of the
closure's JSON output: `implied_by` the `k` of each hypothesis of `lemma`. -/
def forwardEntryJson (propNames : Array Name) (entry : MPKey × Name × List Nat) : Json :=
  let ((k, m), lem, hyps) := entry
  Json.mkObj [
    ("metaprop", toJson s!"DartLean.MP_{k}"),
    ("prop", toJson propNames[m]!.toString),
    ("holds", toJson true),
    ("source", toJson "closure"),
    ("reason", Json.mkObj [
      ("implied_by", toJson hyps),
      ("lemma", toJson lem.toString)])]

/-- The tagged meta-properties that the closure gives without them, all deletable together
(`derivableMPs`): each declaration, sorted by name. -/
def derivableMetaProperties (env : Environment) (propNames : Array Name) :
    Array DartLean.DartMetaPropertyEntry := Id.run do
  let propIdx : NameMap Nat :=
    (propNames.foldl (init := (({} : NameMap Nat), 0)) fun (m, i) p => (m.insert p i, i + 1)).1
  let mut holds : Array (MPKey × DartLean.DartMetaPropertyEntry) := #[]
  for e in dartMetaPropertyExtension.getState env do
    let (some k, some m) := (mpNumOf? e.metaPropName, propIdx.find? e.propName) | continue
    if e.holds then holds := holds.push ((k, m), e)
  let keys : Std.HashSet MPKey := (derivableMPs (holds.map (·.1))).foldl (·.insert ·) {}
  return ((holds.filter fun (key, _) => keys.contains key).map (·.2)).qsort
    (·.name.toString < ·.name.toString)

/-! ### Kernel checks

Each refutation is checked by the kernel, step by step:

* a relation refutation `¬ MP_k P` as the theorem `DartClosure.mpRefute.MP_k.P : lookup₁ → lookup₂
  → ¬ MP_k P`, from `Tables.not_MPsem_of_relHas`/`not_MPsem_of_relLacks`: the two lookups (that
  ring `has` has `P` and ring `lacks` lacks it, on the reason's side) are the only premises, and
  they are what the compiled closure evaluated. An `MP_15` one (image or polynomial relation over
  a commutative ring) has a third, that `has` is commutative (`Tables.not_MP_15_of_relHas`/
  `not_MP_15_of_relLacks`);
* an implication refutation `¬ MP_h P` as `DartClosure.mpStep.MP_h.P : ¬ MP_c P → ¬ MP_h P`, from
  the implication lemma and the `MP_j P` it needs: tagged, or the derived theorem
  `DartClosure.mpForward.MP_j.P` (`ComputeClosure.run` has kernel-checked it and its axioms). -/

/-- `¬ MP_k.{0} P`. -/
def notMPE (k : Nat) (P : Expr) : MetaM Expr := do
  let some f ← elabClosed s!"fun P : DartLean.RingProperty.\{0} => ¬ DartLean.MP_{k}.\{0} P"
    | throwError "can't elaborate ¬ MP_{k}"
  return f.beta #[P]

/-- A negative tag can be a seed only if its proof applies at the closure's universe. -/
def checkedNegativeTags (propNames : Array Name) : MetaM (Std.HashSet Name) := do
  let mut names := {}
  for e in ← extractDartMetaProperties do
    if e.holds then continue
    unless propNames.contains e.propName do
      IO.eprintln s!"  skipped refutation {e.name}: {e.propName} has no closure atom"
      continue
    let some k := mpNumOf? e.metaPropName
      | IO.eprintln s!"  skipped refutation {e.name}: unsupported meta-property {e.metaPropName}"
        continue
    let target ← notMPE k (← propAsRP e.propName)
    unless ← isDefEq (← inferType (← instZero e.name)) target do
      IO.eprintln s!"  skipped refutation {e.name}: its proof does not match the statement at universe 0"
      continue
    let bad := (← collectAxioms e.name).filter (!stdAxioms.contains ·)
    unless bad.isEmpty do
      IO.eprintln s!"  skipped refutation {e.name}: unsupported axioms {bad}"
      continue
    names := names.insert e.name
  return names

/-- Some member of ring `n`. -/
def someMemberE (ringName : Name) (family : Bool) : MetaM Expr := do
  unless family do return mkConst ``PUnit.unit [2]
  let (P, s) ← paramOf ringName
  let ne ← synthInstance (← mkAppM ``Nonempty #[P])
  return mkApp2 (mkConst ``ULift.up [1, s]) P (← mkAppM ``Classical.choice #[ne])

/-- Ring names eligible as counterexamples. A family's universal facts require a member. -/
def inhabitedRings (ringNames : Array Name) (families : Array Bool) : MetaM (Array String) := do
  let mut out := #[]
  let mut memo : NameMap NameSet := {}
  for h : n in [0:ringNames.size] do
    let ring := ringNames[n]
    if families[n]! then
      let (P, u) ← paramOf ring
      let some ne ← synthInstance? (← mkAppM ``Nonempty #[P])
        | IO.eprintln s!"  skipped counterexample witness for {ring}: no Nonempty instance at universe 0"
          continue
      let type ← mkAppM ``Nonempty #[paramE n]
      let member := mkApp2 (mkConst ``ULift.up [1, u]) P (← mkAppM ``Classical.choice #[ne])
      let value ← mkAppOptM ``Nonempty.intro #[some (paramE n), some member]
      let name := (`DartClosure.inhabited).appendIndexAfter n
      if let some err ← tryThm name type value then
        throwError "the kernel rejected the witness for {ring}: {err}"
      let (axs, memo') ← (axiomsMemo name).run memo
      memo := memo'
      let bad := axs.toArray.filter (!stdAxioms.contains ·)
      unless bad.isEmpty do
        IO.eprintln s!"  skipped counterexample witness for {ring}: unsupported axioms {bad}"
        continue
    out := out.push ring.toString
  return out

/-- Kernel-checks the derived refutations `derived` (see above), and that each uses no axiom outside
`stdAxioms`; fails with the kernel's error (or the axioms) on the first that isn't. `families` and
`ringNames` are indexed like the tables' rings; `fuel` is the closure's. Run after
`ComputeClosure.run`, which has checked the axioms of `DartClosure.sound`. -/
def checkRefutations (ringNames : Array Name) (families : Array Bool) (propNames : Array Name)
    (derived : Array (MPKey × MPReason)) (forward : Array (MPKey × Name × List Nat)) (fuel : Nat) :
    MetaM Unit := do
  let env ← getEnv
  let mut tagged : Std.HashMap MPKey Name := {}
  let propIdx : NameMap Nat :=
    (propNames.foldl (init := (({} : NameMap Nat), 0)) fun (m, i) p => (m.insert p i, i + 1)).1
  for e in dartMetaPropertyExtension.getState env do
    let (some k, some m) := (mpNumOf? e.metaPropName, propIdx.find? e.propName) | continue
    if e.holds then tagged := tagged.insert (k, m) e.name
  for ((k, m), _) in forward do
    tagged := tagged.insert (k, m) (mpForwardName k propNames[m]!)
  -- constants known to use only `stdAxioms`; `DartClosure.sound` covers what it is built from
  let clean : NameSet := [`DartClosure.sound, `DartClosure.valid, `DartClosure.input,
    `DartClosure.tables].foldl NameSet.insert {}
  let mut thms : Array (Name × Expr × Expr) := #[]
  for ((k, m), reason) in derived do
    let P ← propAsRP propNames[m]!
    let target ← notMPE k P
    let name := `DartClosure ++ (match reason with | .relation .. => `mpRefute | _ => `mpStep) ++
      Name.mkSimple s!"MP_{k}" ++ Name.mkSimple (lastStr propNames[m]!)
    let (ty, val) ← match reason with
      | .relation _ has lacks right kind viaHas pf => do
        let ltOf (i : Nat) := mkApp3 (mkConst ``of_decide_eq_true)
          (mkApp4 (mkConst ``LT.lt [0]) (mkConst ``Nat) (mkConst ``instLTNat) (natE i)
            (mkApp (mkConst `DartLean.Closure.Tables.nProps) tablesE))
          (mkApp2 (mkConst ``Nat.decLt) (natE i) (mkApp (mkConst `DartLean.Closure.Tables.nProps) tablesE))
          (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
        let lt := ltOf m
        let common := #[tablesE, mkConst `DartClosure.input, mkConst `DartClosure.valid, natE fuel,
          relKindE kind, natE lacks, natE has, natE m]
        let (app, nHyps) ← if k == 15 then do
            -- an image or polynomial relation over a commutative ring
            let some i₁ := propIdx.find? `DartLean.P_1 | throwError "P_1 is not a `@[dart_property]`"
            let kindTy := mkConst `DartLean.Closure.RelKind
            let eqK (x : Expr) := mkApp3 (mkConst ``Eq [1]) kindTy (relKindE kind) x
            let (l, r') := (eqK (relKindE .image), eqK (relKindE .polynomial))
            let refl := mkApp2 (mkConst ``Eq.refl [1]) kindTy (relKindE kind)
            let hk := if kind == .image then mkApp3 (mkConst ``Or.inl) l r' refl
              else mkApp3 (mkConst ``Or.inr) l r' refl
            let lem := mkConst (if viaHas then `DartLean.Closure.Tables.not_MP_15_of_relHas
              else `DartLean.Closure.Tables.not_MP_15_of_relLacks)
            pure (mkAppN lem (common ++ #[natE i₁, boolE right, pf, hk, lt, ltOf i₁,
              mkConst `DartClosure.P_1_eq]), 3)
          else
            let lem := mkConst (if viaHas then `DartLean.Closure.Tables.not_MPsem_of_relHas
              else `DartLean.Closure.Tables.not_MPsem_of_relLacks)
            pure (mkAppN lem (common ++ #[boolE right, pf, lt]), 2)
        let mem ← someMemberE ringNames[if viaHas then lacks else has]! families[if viaHas then lacks else has]!
        forallBoundedTelescope (← inferType app) (some nHyps) fun hs _ => do
          let ty ← mkForallFVars hs target
          let val ← mkLambdaFVars hs (mkApp (mkAppN app hs) mem)
          pure (ty, val)
      | .stated decl => pure (target, ← instZero decl)
      | .implication lem c => do
        let ci ← getConstInfo lem
        let lemE := mkApp (mkConst lem (ci.levelParams.map fun _ => Level.zero)) P
        let some (_, hyps, _) := mpImplications.find? (·.1 == lem)
          | throwError "{lem} is not in mpImplications"
        let notC ← notMPE c P
        withLocalDeclD `hc notC fun hc => do
          let mpH := target.appArg!
          withLocalDeclD `hh mpH fun hh => do
            let mut args := #[]
            for j in hyps do
              if j == k then args := args.push hh
              else
                let some t := tagged.get? (j, m) | throwError "MP_{j} {propNames[m]!} has no proof"
                args := args.push (← instZero t)
            let body := mkApp hc (mkAppN lemE args)
            pure (← mkForallFVars #[hc] target, ← mkLambdaFVars #[hc, hh] body)
    thms := thms.push (name, ty, val)
  let errs ← tryThms thms
  let mut memo : NameMap NameSet := clean.foldl (·.insert · {}) {}
  for h : i in [0:thms.size] do
    let (name, ty, val) := thms[i]
    if let some err := errs[i]! then
      throwError "the kernel rejected the meta-property refutation {name}: {err}"
    let mut bad := #[]
    for c in ty.getUsedConstants ++ val.getUsedConstants do
      let (axs, memo') ← (axiomsMemo c).run memo
      memo := memo'
      bad := bad ++ axs.toArray.filter (!stdAxioms.contains ·)
    unless bad.isEmpty do
      throwError "the meta-property refutation {name} uses the axioms {bad}"

end ComputeClosure
