module

public import DartLean.Slop.Closure.Clause
public import Std.Data.HashMap.Lemmas

@[expose] public section

/-!
# Soundness of the ring-property closure

For any interpretation of the closure's data in which its input is valid, every property fact
`closure` outputs holds (`DartLean.Closure.closure_sound`). An interpretation gives each ring `n` a
type of members (a single ring has one, a family one per parameter); a property fact with value
`v` holds when every member satisfies the atom iff `v = true`. A schema must hold at every member
of every ring, a ring schema `(n, s)` only at the members of ring `n`. Nothing here is about
rings: see `DartLean.Closure.Tables.closure_has_left` and its siblings in
`DartLean.Slop.Closure.Model` for the statement about real rings and `RingProperty`s.
-/

namespace DartLean.Closure

universe u

/-- What the closure's data means: the members of ring `n`, whether member `p` has property `m` on
side `right`, and whether property `m` has the meta-property of a relation kind. -/
structure Interp where
  Member : Nat → Type u
  sat : (n : Nat) → Member n → Nat → Bool → Prop
  mp : RelKind → Nat → Prop

namespace Interp

variable (I : Interp.{u})

/-- Property fact `f` has value `v`: every member of its ring has the property iff `v = true`. -/
def Holds (f : PropertyFact) (v : Bool) : Prop :=
  ∀ p : I.Member f.ring, (I.sat f.ring p f.prop f.right ↔ v = true)

/-- Literal `l` holds at member `p` of ring `n`. -/
def LitSat (n : Nat) (p : I.Member n) (l : SLit) : Prop :=
  I.sat n p l.prop l.right ↔ l.pos = true

/-- Schema `s` holds at every member of ring `n`. -/
def RingSchemaValid (n : Nat) (s : Schema) : Prop :=
  ∀ p : I.Member n, ∃ l ∈ s, I.LitSat n p l

/-- Schema `s` holds at every member of every ring. -/
def SchemaValid (s : Schema) : Prop :=
  ∀ n, I.RingSchemaValid n s

/-- Link `lk` is sound for every property with its kind's meta-property. -/
def LinkValid (lk : Link) : Prop :=
  ∀ m, I.mp lk.kind m → ∀ r, I.Holds ⟨lk.src, m, r⟩ lk.value → I.Holds ⟨lk.dst, m, r⟩ lk.value

/-- The state only records property facts that hold. -/
def Inv (st : State) : Prop :=
  ∀ f v, st[f]? = some v → I.Holds f v

end Interp

/-- Every unit, schema, ring schema, link and meta-property of `inp` is valid. -/
structure Input.Valid (I : Interp.{u}) (inp : Input) : Prop where
  units : ∀ g ∈ inp.units, ∀ u ∈ g, I.Holds u.1 u.2
  schemas : ∀ g ∈ inp.schemas, ∀ s ∈ g, I.SchemaValid s
  ringSchemas : ∀ g ∈ inp.ringSchemas, ∀ x ∈ g, I.RingSchemaValid x.1 x.2
  links : ∀ g ∈ inp.links, ∀ lk ∈ g, I.LinkValid lk
  mps : ∀ g ∈ inp.mps, ∀ km ∈ g, I.mp km.1 km.2

variable {I : Interp.{u}}

theorem foldl_inv {α : Type _} {β : Type _} (P : β → Prop) (f : β → α → β) :
    ∀ (l : List α) (b : β), (∀ b x, x ∈ l → P b → P (f b x)) → P b → P (l.foldl f b)
  | [], _, _, hb => hb
  | x :: l, b, h, hb =>
    foldl_inv P f l (f b x) (fun b' y hy => h b' y (List.mem_cons_of_mem x hy))
      (h b x List.mem_cons_self hb)

theorem Interp.Inv.empty : I.Inv {} := by
  intro f v h
  simp at h

theorem Interp.Inv.insert {st : State} (hst : I.Inv st) {f : PropertyFact} {v : Bool}
    (hf : I.Holds f v) : I.Inv (st.insert f v) := by
  intro f' v' h
  rw [Std.HashMap.getElem?_insert] at h
  split at h
  · next he =>
    rw [beq_iff_eq] at he
    subst he
    cases h
    exact hf
  · exact hst f' v' h

theorem Interp.Inv.stepSchema {st : State} (hst : I.Inv st) {n : Nat} {s : Schema}
    (hs : I.RingSchemaValid n s) : I.Inv (Closure.stepSchema st n s) := by
  unfold Closure.stepSchema
  split
  · next u heq =>
    split
    · refine hst.insert fun p => ?_
      obtain ⟨l, hl, hsat⟩ := hs p
      by_cases hf : litVal st n l = some false
      · exfalso
        unfold litVal at hf
        cases hb : st[l.fact n]? with
        | none => simp [hb] at hf
        | some b =>
          simp only [hb, Option.map_some, Option.some.injEq] at hf
          have hb' := hst _ _ hb p
          simp only [SLit.fact] at hb'
          unfold Interp.LitSat at hsat
          cases b <;> cases hp : l.pos <;> simp_all
      · have hmem : l ∈ (s.filter (fun l => litVal st n l != some false)).eraseDups :=
          List.mem_eraseDups.2 (List.mem_filter.2 ⟨hl, by simpa using hf⟩)
        rw [heq, List.mem_singleton] at hmem
        subst hmem
        exact hsat
    · exact hst
  · exact hst

theorem Interp.Inv.stepLinkAt {st : State} (hst : I.Inv st) {lk : Link} (hlk : I.LinkValid lk)
    {m : Nat} (hm : I.mp lk.kind m) (r : Bool) : I.Inv (Closure.stepLinkAt st lk m r) := by
  unfold Closure.stepLinkAt
  split
  · next h => exact hst.insert (hlk m hm r (hst _ _ h.1))
  · exact hst

theorem Interp.Inv.stepLink {mps : List (RelKind × Nat)} (hmps : ∀ km ∈ mps, I.mp km.1 km.2)
    {st : State} (hst : I.Inv st) {lk : Link} (hlk : I.LinkValid lk) :
    I.Inv (Closure.stepLink mps st lk) := by
  refine foldl_inv I.Inv _ mps st (fun st km hkm h => ?_) hst
  split
  · next he =>
    have hm : I.mp lk.kind km.2 := he ▸ hmps km hkm
    exact (h.stepLinkAt hlk hm false).stepLinkAt hlk hm true
  · exact h

theorem Interp.Inv.pass {inp : Input} (hv : inp.Valid I) {st : State} (hst : I.Inv st) :
    I.Inv (Closure.pass inp st) := by
  have hmps : ∀ km ∈ inp.mps.flatten, I.mp km.1 km.2 := by
    intro km hkm
    obtain ⟨g, hg, hkg⟩ := List.mem_flatten.1 hkm
    exact hv.mps g hg km hkg
  unfold Closure.pass
  refine foldl_inv I.Inv _ _ _ (fun st g hg h => ?_) ?_
  · exact foldl_inv I.Inv _ _ _ (fun st x hx h => h.stepSchema (hv.ringSchemas g hg x hx)) h
  refine foldl_inv I.Inv _ _ _ (fun st n _ h => ?_) ?_
  · exact foldl_inv I.Inv _ _ _ (fun st g hg h =>
      foldl_inv I.Inv _ _ _ (fun st s hs h => h.stepSchema (hv.schemas g hg s hs n)) h) h
  · exact foldl_inv I.Inv _ _ _ (fun st g hg h =>
      foldl_inv I.Inv _ _ _ (fun st lk hlk h => h.stepLink hmps (hv.links g hg lk hlk)) h) hst

theorem Interp.Inv.initState {inp : Input} (hv : inp.Valid I) : I.Inv (Closure.initState inp) := by
  unfold Closure.initState
  refine foldl_inv I.Inv _ _ _ (fun st g hg h => ?_) Interp.Inv.empty
  refine foldl_inv I.Inv _ _ _ (fun st u hu h => ?_) h
  split
  · exact h
  · exact h.insert (hv.units g hg u hu)

theorem Interp.Inv.loop {inp : Input} (hv : inp.Valid I) :
    ∀ (fuel : Nat) {st : State}, I.Inv st → I.Inv (Closure.loop inp fuel st)
  | 0, _, hst => hst
  | k + 1, st, hst => by
    unfold Closure.loop
    have h := hst.pass hv
    dsimp only
    split
    · exact h
    · exact Interp.Inv.loop hv k h

/-- **Soundness**: every property fact the closure outputs holds. -/
theorem closure_sound {inp : Input} (hv : inp.Valid I) (fuel : Nat) :
    ∀ f v, (closure inp fuel)[f]? = some v → I.Holds f v :=
  (Interp.Inv.initState hv).loop hv fuel

end DartLean.Closure
