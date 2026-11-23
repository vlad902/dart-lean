import DartLean.Slop.Closure.Clause

/-!
# Why the closure decides each fact

A copy of `DartLean.Closure.closure` (`DartLean/Slop/Closure/Clause.lean`) that also records, for
each property fact, the step that decided it: a unit, a schema fired at the fact's ring, a ring
schema (of the fact's ring), or a link fired for the fact's property and side. It visits units,
links, schemas and ring schemas in the same order as `DartLean.Closure.pass`, so it decides the
same facts with the same values; `export_results --closure` checks that it does and fails
otherwise.

Nothing here is verified: it only explains output that `DartClosure.sound` covers. Each step's
premises were decided before the step fired, so following them always ends at units.
-/

namespace ComputeClosure.Trace

open DartLean.Closure

/-- The step that decided a property fact. Group and item indices are into the closure's
`Input`: `unit g` is a unit of `inp.units[g]`, `schema g i` is `inp.schemas[g][i]` at the fact's
ring (its other literals are false there), `ringSchema g i` is `inp.ringSchemas[g][i]` (a schema of
the fact's ring), `link g i` is `inp.links[g][i]` for the fact's property and side (the link's
source has the value it moves). -/
inductive Why where
  | unit (g : Nat)
  | schema (g i : Nat)
  | ringSchema (g i : Nat)
  | link (g i : Nat)
  deriving Inhabited, Repr

/-- The closure's state, with the step that decided each fact. -/
abbrev TState := Std.HashMap PropertyFact (Bool × Why)

/-- `DartLean.Closure.litVal`. -/
def litVal (st : TState) (n : Nat) (l : SLit) : Option Bool :=
  st[l.fact n]?.map (·.1 == l.pos)

/-- `DartLean.Closure.stepSchema`, recording `why`. -/
def stepSchema (why : Why) (st : TState) (n : Nat) (s : Schema) : TState :=
  match (s.filter (fun l => litVal st n l != some false)).eraseDups with
  | [u] => if litVal st n u = none then st.insert (u.fact n) (u.pos, why) else st
  | _ => st

/-- `DartLean.Closure.stepLinkAt`, recording `why`. -/
def stepLinkAt (why : Why) (st : TState) (lk : Link) (m : Nat) (r : Bool) : TState :=
  if (st[(⟨lk.src, m, r⟩ : PropertyFact)]?.map (·.1)) = some lk.value ∧
      st[(⟨lk.dst, m, r⟩ : PropertyFact)]?.isNone then
    st.insert ⟨lk.dst, m, r⟩ (lk.value, why)
  else st

/-- `DartLean.Closure.stepLink`, recording `why`. -/
def stepLink (mps : List (RelKind × Nat)) (why : Why) (st : TState) (lk : Link) : TState :=
  mps.foldl (fun st km =>
    if km.1 = lk.kind then stepLinkAt why (stepLinkAt why st lk km.2 false) lk km.2 true else st) st

/-- The input's groups, with their indices. -/
structure Indexed where
  mps : List (RelKind × Nat)
  links : List (List (Link × Nat) × Nat)
  schemas : List (List (Schema × Nat) × Nat)
  ringSchemas : List (List ((Nat × Schema) × Nat) × Nat)

def Indexed.of (inp : Input) : Indexed where
  mps := inp.mps.flatten
  links := inp.links.zipIdx.map fun (g, gi) => (g.zipIdx, gi)
  schemas := inp.schemas.zipIdx.map fun (g, gi) => (g.zipIdx, gi)
  ringSchemas := inp.ringSchemas.zipIdx.map fun (g, gi) => (g.zipIdx, gi)

/-- `DartLean.Closure.pass`, recording steps. -/
def pass (inp : Input) (ix : Indexed) (st : TState) : TState :=
  let st := ix.links.foldl (fun st (g, gi) =>
    g.foldl (fun st (lk, i) => stepLink ix.mps (.link gi i) st lk) st) st
  let st := (List.range inp.nRings).foldl (fun st n =>
    ix.schemas.foldl (fun st (g, gi) =>
      g.foldl (fun st (s, i) => stepSchema (.schema gi i) st n s) st) st) st
  ix.ringSchemas.foldl (fun st (g, gi) =>
    g.foldl (fun st ((n, s), i) => stepSchema (.ringSchema gi i) st n s) st) st

/-- `DartLean.Closure.initState`, recording each unit's group. -/
def initState (inp : Input) : TState :=
  inp.units.zipIdx.foldl (fun st (g, gi) =>
    g.foldl (fun st u => if st.contains u.1 then st else st.insert u.1 (u.2, .unit gi)) st) {}

/-- `DartLean.Closure.loop`, recording steps. -/
def loop (inp : Input) (ix : Indexed) : Nat → TState → TState
  | 0, st => st
  | k + 1, st =>
    let st' := pass inp ix st
    if st'.size = st.size then st' else loop inp ix k st'

/-- `DartLean.Closure.closure`, with the step that decided each fact. -/
def closure (inp : Input) (fuel : Nat) : TState :=
  loop inp (Indexed.of inp) fuel (initState inp)

/-- Whether `t` decides exactly the facts of `st`, with the same values. -/
def agrees (t : TState) (st : State) : Bool :=
  t.size == st.size && t.fold (fun ok f (v, _) => ok && st[f]? == some v) true

end ComputeClosure.Trace
