module

public import DartLean.Slop.Rings.R_163.ACCPNormal
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.LinearAlgebra.Matrix.Reindex

@[expose] public section

namespace DartLean.R163ACCP

/-! # The buffered alphabet for the finite row model

A terminal state records only the data tested by the next letter. The
encoding delays a final `a₀` or `b₀`, since those are the only literals
that may be changed by a nonmonomial relation when appending a letter.
-/

/-- The finite data of the previous literal that control the next transition. -/
inductive Vertex (Tower : Type) where
  | start
  | aZero
  | bZero
  | left (hooks : Finset Tower)
  | right
  | tower (label : Option Tower)
  deriving DecidableEq, Fintype

/-- A pending letter is an `a₀` or `b₀` whose edge has not been emitted. -/
def pendingLiteral (b : Bool) : Let163 := if b then LB163 0 else LA163 0

/-- Matrix states store the graph endpoint and possibly one pending left literal. -/
abbrev BufferState (Tower : Type) := Vertex Tower × Option Bool

abbrev Edges (Tower : Type) := Vertex Tower × Let163

variable (T : Finset Let163)

abbrev TowerLabel (T : Finset Let163) := {a : Let163 // a ∈ T}

noncomputable def hooks (a : Let163) : Finset (TowerLabel T) := by
  classical
  exact Finset.univ.filter fun v => kill163 a v.val

open Classical in
noncomputable def vertex : Let163 → Vertex (TowerLabel T)
  | a@(.g (.a i)) => if i = 0 then .aZero else .left (hooks T a)
  | a@(.g (.b i)) => if i = 0 then .bZero else .left (hooks T a)
  | .g (.c _) | .g (.d _) => .right
  | a@(.x _ _) | a@(.y _ _) =>
    if ha : a ∈ T then .tower (some ⟨a, ha⟩) else .tower none

/-- This input alphabet consists of every base letter and the retained towers. -/
def retained (a : Let163) : Prop := positionLabel (discard T) a = false

lemma retained_of_mem {a : Let163} (ha : a ∈ T) : retained T a := by
  classical
  cases a <;> simp [retained, positionLabel, discard, ha]

lemma retained_base (g : Gen163) : retained T (.g g) := rfl

lemma retained_iff_clear (w : List Let163) :
    (∀ a ∈ w, retained T a) ↔ Clear (positions (discard T) w) := by
  simp [Clear, positions, retained, List.mem_map, not_exists]

lemma retained_tower_mem {m : ℕ} {S : Finset (Sig163 m)} :
    (retained T (.x m S) ↔ .x m S ∈ T) ∧ (retained T (.y m S) ↔ .y m S ∈ T) := by
  classical
  simp [retained, positionLabel, discard]

@[simp] lemma vertex_not_start (a : Let163) : vertex T a ≠ .start := by
  classical
  cases a with
  | g g => cases g <;> simp [vertex] <;> split <;> simp
  | x m S => by_cases h : Let163.x m S ∈ T <;> simp [vertex, h]
  | y m S => by_cases h : Let163.y m S ∈ T <;> simp [vertex, h]

/-- Legality of an edge out of a vertex. An allowed follower of a positive left letter
checks its stored hooks, and every right base letter forbids precisely the tower `y` followers. -/
def follow (q : Vertex (TowerLabel T)) (a : Let163) : Prop :=
  retained T a ∧
    match q with
    | .start => True
    | .aZero => Allowed (LA163 0) a
    | .bZero => Allowed (LB163 0) a
    | .left H => ∀ b : TowerLabel T, b.val = a → b ∉ H
    | .right => Allowed (LC163 0) a
    | .tower none => False
    | .tower (some u) => Allowed u.val a

lemma leading_pos_a (i : ℕ) (h : i ≠ 0) (a : Let163) : ¬ leading (LA163 i) a := by
  cases i with
  | zero => exact False.elim (h rfl)
  | succ i => cases a with
    | g g => cases g <;> simp [leading]
    | x n S => simp [leading]
    | y n S => simp [leading]

lemma leading_pos_b (i : ℕ) (h : i ≠ 0) (a : Let163) : ¬ leading (LB163 i) a := by
  cases i with
  | zero => exact False.elim (h rfl)
  | succ i => cases a with
    | g g => cases g <;> simp [leading]
    | x n S => simp [leading]
    | y n S => simp [leading]

lemma follow_left {u a : Let163} (hu : ∃ i ≠ 0, u = LA163 i ∨ u = LB163 i)
    (ha : retained T a) :
    follow T (.left (hooks T u)) a ↔ Allowed u a := by
  classical
  obtain ⟨i, hi, hcase⟩ := hu
  have hn : ¬ leading u a := by
    rcases hcase with rfl | rfl
    · exact leading_pos_a i hi a
    · exact leading_pos_b i hi a
  rcases hcase with rfl | rfl
  all_goals
    simp only [follow, ha, true_and, Allowed, hn, not_false_eq_true, and_true]
    constructor
    · intro he hk
      have hm : a ∈ T := by
        cases a with
        | g g => exact False.elim (not_kill163_g_g _ _ hk)
        | x m S => exact ((retained_tower_mem T).1.1 ha)
        | y m S => exact ((retained_tower_mem T).2.1 ha)
      exact he ⟨a, hm⟩ rfl (by simp [hooks, hk])
    · rintro he ⟨b, hb⟩ rfl
      simp [hooks, he]

lemma right_allowed {u : Let163} (hu : IsH u) (a : Let163) :
    Allowed (LC163 0) a ↔ Allowed u a := by
  rcases hu <;> cases a <;> simp [Allowed, leading, kill163]

lemma follow_vertex {u a : Let163} (hu : retained T u) :
    follow T (vertex T u) a ↔ retained T a ∧ Allowed u a := by
  classical
  by_cases ha : retained T a
  · simp only [ha, true_and]
    cases u with
    | g g =>
      cases g with
      | a i =>
        by_cases hi : i = 0
        · subst i; simp [vertex, follow, ha]
        · simp only [vertex, hi, ↓reduceIte]
          exact follow_left T ⟨i, hi, Or.inl rfl⟩ ha
      | b i =>
        by_cases hi : i = 0
        · subst i; simp [vertex, follow, ha]
        · simp only [vertex, hi, ↓reduceIte]
          exact follow_left T ⟨i, hi, Or.inr rfl⟩ ha
      | c i => simpa [vertex, follow, ha] using right_allowed (.c i) a
      | d i => simpa [vertex, follow, ha] using right_allowed (.d i) a
    | x m S =>
      have hm := (retained_tower_mem T).1.1 hu
      simp [vertex, hm, follow, ha]
    | y m S =>
      have hm := (retained_tower_mem T).2.1 hu
      simp [vertex, hm, follow, ha]
  · simp [follow, ha]

/-- Encode the edges traveled by a sequence of literals from a given vertex. -/
noncomputable def path : Vertex (TowerLabel T) → List Let163 → List (Edges (TowerLabel T))
  | _, [] => []
  | q, a :: w => (q, a) :: path (vertex T a) w

/-- A normal word with its final buffer separated. -/
noncomputable def encodeFrom (initial : Vertex (TowerLabel T)) (w : List Let163) :
    BufferState (TowerLabel T) × List (Edges (TowerLabel T)) :=
  match w.reverse with
  | [] => ((initial, none), [])
  | a :: l =>
    let p := l.reverse
    let q := (p.getLast?).elim initial (vertex T)
    match a with
    | .g (.a 0) => ((q, some false), path T initial p)
    | .g (.b 0) => ((q, some true), path T initial p)
    | a => ((vertex T a, none), path T initial w)

noncomputable abbrev encode := encodeFrom T .start

/-- Recover the literals recorded by an encoded path and its pending state. -/
def decode (s : BufferState (TowerLabel T)) (p : List (Edges (TowerLabel T))) : List Let163 :=
  p.map Prod.snd ++ (s.2.toList.map pendingLiteral)

lemma path_literals (q : Vertex (TowerLabel T)) (w : List Let163) :
    (path T q w).map Prod.snd = w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => simp [path, ih]

lemma decode_encode (w : List Let163) : decode T (encode T w).1 (encode T w).2 = w := by
  unfold encode encodeFrom
  split
  · rename_i h
    have hw := congrArg List.reverse h
    simpa [decode] using hw.symm
  · rename_i a l h
    have hw : w = l.reverse ++ [a] := by simpa using congrArg List.reverse h
    rw [hw]
    cases a with
    | g g =>
      cases g with
      | a i => cases i <;> simp [decode, path_literals, pendingLiteral]
      | b i => cases i <;> simp [decode, path_literals, pendingLiteral]
      | c i => simp [decode, path_literals]
      | d i => simp [decode, path_literals]
    | x m S => simp [decode, path_literals]
    | y m S => simp [decode, path_literals]

lemma encode_injective : Function.Injective (encode T) := by
  intro u v h
  have e := congrArg (fun p => decode T p.1 p.2) h
  simpa only [decode_encode] using e

/-- An edge list is a trail if each edge starts where the previous one ends
and appends a legal literal. -/
def Trail : Vertex (TowerLabel T) → List (Edges (TowerLabel T)) → Vertex (TowerLabel T) → Prop
  | q, [], r => q = r
  | q, (p, a) :: w, r => q = p ∧ follow T p a ∧ Trail (vertex T a) w r

lemma trail_append_iff {q r t : Vertex (TowerLabel T)}
    {u v : List (Edges (TowerLabel T))} (hv : Trail T r v t) :
    Trail T q (u ++ v) t ↔ Trail T q u r := by
  induction u generalizing q with
  | nil =>
    cases v with
    | nil => exact (show q = t ↔ q = r from by rw [show r = t from hv])
    | cons a v =>
      rcases a with ⟨s,a⟩
      obtain ⟨hr, ha, htail⟩ := hv
      change (q = s ∧ follow T s a ∧ Trail T (vertex T a) v t) ↔ q = r
      rw [hr]
      exact ⟨fun h => h.1, fun h => ⟨h, ha, htail⟩⟩
  | cons a u ih =>
    rcases a with ⟨s,a⟩
    change (_ ∧ _ ∧ Trail T (vertex T a) (u ++ v) t) ↔
      (_ ∧ _ ∧ Trail T (vertex T a) u r)
    rw [ih]

lemma trail_to_path {q r : Vertex (TowerLabel T)} {w : List (Edges (TowerLabel T))}
    (hw : Trail T q w r) : path T q (w.map Prod.snd) = w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    rcases a with ⟨s,a⟩
    obtain ⟨rfl, _, h⟩ := hw
    simp [path, ih h]

lemma trail_endpoint {q r : Vertex (TowerLabel T)} {w : List (Edges (TowerLabel T))}
    (hw : Trail T q w r) :
    ((w.map Prod.snd).getLast?).elim q (vertex T) = r := by
  induction w generalizing q with
  | nil => exact hw
  | cons a w ih =>
    rcases a with ⟨s,a⟩
    obtain ⟨rfl, _, h⟩ := hw
    cases w with
    | nil => exact h
    | cons e w =>
      have he := ih h
      rw [List.map_cons, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at he
      simpa only [List.map_cons, List.getLast_cons_cons,
        List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.elim_some] using he

lemma trail_retained {q r : Vertex (TowerLabel T)} {w : List (Edges (TowerLabel T))}
    (hw : Trail T q w r) : ∀ a ∈ w.map Prod.snd, retained T a := by
  induction w generalizing q with
  | nil => simp
  | cons a w ih =>
    rcases a with ⟨s,a⟩
    obtain ⟨_, ha, h⟩ := hw
    intro l hl
    rw [List.map_cons, List.mem_cons] at hl
    rcases hl with rfl | hl
    · exact ha.1
    · exact ih h _ hl

lemma trail_normal {q r : Vertex (TowerLabel T)} {w : List (Edges (TowerLabel T))}
    (hw : Trail T q w r) : Normal (w.map Prod.snd) := by
  induction w generalizing q with
  | nil => exact List.IsChain.nil
  | cons a w ih =>
    rcases a with ⟨s,a⟩
    obtain ⟨_, ha, h⟩ := hw
    cases w with
    | nil => exact List.IsChain.singleton _
    | cons b w =>
      rcases b with ⟨t,b⟩
      have hn := ih h
      obtain ⟨e, hb, _⟩ := h
      rw [← e] at hb
      exact List.isChain_cons_cons.2 ⟨((follow_vertex T ha.1).1 hb).2, hn⟩

lemma trail_prepend_path {a : Let163} {l : List Let163} (ha : retained T a)
    (hl : ∀ b ∈ l, retained T b) (hn : Normal (a :: l)) :
    Trail T (vertex T a) (path T (vertex T a) l)
      ((l.getLast?).elim (vertex T a) (vertex T)) := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨hab, htail⟩ := List.isChain_cons_cons.1 hn
    have hb := hl b (List.mem_cons_self ..)
    have hf := (follow_vertex T ha).2 ⟨hb, hab⟩
    have h := ih hb (fun c hc => hl c (List.mem_cons_of_mem _ hc)) htail
    have ht := And.intro (rfl : vertex T a = vertex T a) (And.intro hf h)
    cases l <;> exact ht

lemma trail_path_from_start {w : List Let163}
    (hr : ∀ b ∈ w, retained T b) (hn : Normal w) :
    Trail T .start (path T .start w) (w.getLast?.elim .start (vertex T)) := by
  cases w with
  | nil => rfl
  | cons b w =>
    have hb := hr b (List.mem_cons_self ..)
    have h := trail_prepend_path T hb (fun c hc => hr c (List.mem_cons_of_mem _ hc)) hn
    have ht := And.intro (rfl : (Vertex.start : Vertex (TowerLabel T)) = .start)
      (And.intro (show follow T .start b from ⟨hb, trivial⟩) h)
    cases w <;> exact ht

lemma trail_encode {w : List Let163} (hr : ∀ b ∈ w, retained T b) (hn : Normal w) :
    Trail T .start (encode T w).2 (encode T w).1.1 := by
  unfold encode encodeFrom
  split
  · rfl
  · rename_i a l he
    have hw : w = l.reverse ++ [a] := by simpa using congrArg List.reverse he
    have hp : ∀ b ∈ l.reverse, retained T b := fun b hb =>
      hr b (hw ▸ List.mem_append_left _ hb)
    have hnp : Normal l.reverse := by
      rw [hw] at hn
      exact hn.left_of_append
    -- The prefix is used only in the two buffered cases.
    have hs := trail_path_from_start T hp hnp
    have ht := trail_path_from_start T hr hn
    rw [hw] at ht
    have ht' : Trail T .start (path T .start w) (vertex T a) := by
      rw [hw]
      simpa using ht
    cases a with
    | g g =>
      cases g with
      | a i => cases i <;> assumption
      | b i => cases i <;> assumption
      | c i => exact ht'
      | d i => exact ht'
    | x m S => exact ht'
    | y m S => exact ht'

/-- Stable states cannot end in a buffered literal. Pending states retain
the legality of the delayed edge. -/
def Coherent (s : BufferState (TowerLabel T)) : Prop :=
  match s.2 with
  | none => s.1 ≠ .aZero ∧ s.1 ≠ .bZero
  | some b => follow T s.1 (pendingLiteral b)

lemma path_append (q : Vertex (TowerLabel T)) (u v : List Let163) :
    path T q (u ++ v) =
      path T q u ++ path T (u.getLast?.elim q (vertex T)) v := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih =>
    cases u with
    | nil => rfl
    | cons b u =>
      change (q, a) :: path T (vertex T a) ((b :: u) ++ v) =
        (q, a) :: (path T (vertex T a) (b :: u) ++
          path T ((a :: b :: u).getLast?.elim q (vertex T)) v)
      apply congrArg ((q, a) :: ·)
      rw [List.getLast?_cons_cons]
      have h := ih (vertex T a)
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at h ⊢
      exact h

lemma endpoint_append (q : Vertex (TowerLabel T)) (u v : List Let163) :
    ((u ++ v).getLast?).elim q (vertex T) =
      v.getLast?.elim (u.getLast?.elim q (vertex T)) (vertex T) := by
  rw [List.getLast?_append]
  cases v.getLast? <;> rfl

/-- The concrete concatenation law used when a local rewrite replaces a
pending suffix. The already emitted prefix is unchanged. -/
lemma encodeFrom_append (q : Vertex (TowerLabel T)) (u v : List Let163) (hv : v ≠ []) :
    encodeFrom T q (u ++ v) =
      ((encodeFrom T (u.getLast?.elim q (vertex T)) v).1,
        path T q u ++ (encodeFrom T (u.getLast?.elim q (vertex T)) v).2) := by
  obtain ⟨a, l, hl⟩ : ∃ a l, v.reverse = a :: l := by
    cases h : v.reverse with
    | nil =>
      have : v = [] := by simpa using congrArg List.reverse h
      exact False.elim (hv this)
    | cons a l => exact ⟨a, l, rfl⟩
  have hrev : (u ++ v).reverse = a :: (l ++ u.reverse) := by simp [hl]
  have hp : (l ++ u.reverse).reverse = u ++ l.reverse := by simp
  unfold encodeFrom
  rw [hrev, hl]
  simp only [hp, endpoint_append, path_append T q]
  cases a with
  | g g =>
    cases g with
    | a i => cases i <;> rfl
    | b i => cases i <;> rfl
    | c _ => rfl
    | d _ => rfl
  | x _ _ => rfl
  | y _ _ => rfl

lemma trail_decode {s : BufferState (TowerLabel T)} (hs : Coherent T s)
    {p : List (Edges (TowerLabel T))} (hp : Trail T .start p s.1) :
    Normal (decode T s p) ∧ ∀ a ∈ decode T s p, retained T a := by
  rcases s with ⟨q, _ | b⟩
  · simpa [decode] using And.intro (trail_normal T hp) (trail_retained T hp)
  · have hl : Trail T q [(q, pendingLiteral b)] (vertex T (pendingLiteral b)) :=
      ⟨rfl, hs, rfl⟩
    have ht := (trail_append_iff T hl).2 hp
    have hn := trail_normal T ht
    have hr := trail_retained T ht
    simpa only [decode, Option.toList_some, List.map_append, List.map_cons, List.map_nil]
      using And.intro hn hr

lemma encode_append_pending (u : List Let163) (b : Bool) :
    encode T (u ++ [pendingLiteral b]) =
      ((u.getLast?.elim .start (vertex T), some b), path T .start u) := by
  cases b <;> simp [encodeFrom, pendingLiteral]

lemma encode_of_trail {s : BufferState (TowerLabel T)} (hs : Coherent T s)
    {p : List (Edges (TowerLabel T))} (hp : Trail T .start p s.1) :
    encode T (decode T s p) = (s, p) := by
  have he := trail_endpoint T hp
  have hh := trail_to_path T hp
  rcases s with ⟨q, _ | b⟩
  · change q ≠ .aZero ∧ q ≠ .bZero at hs
    change (p.map Prod.snd).getLast?.elim .start (vertex T) = q at he
    simp only [decode, Option.toList_none, List.map_nil, List.append_nil]
    unfold encode encodeFrom
    split
    · rename_i hw
      have hp0 : p.map Prod.snd = [] := by simpa using congrArg List.reverse hw
      rw [hp0] at he hh
      exact Prod.ext (congrArg (·, none) he) hh
    · rename_i a l hw
      have hu : p.map Prod.snd = l.reverse ++ [a] := by simpa using congrArg List.reverse hw
      have hq : vertex T a = q := by simpa [hu] using he
      cases a with
      | g g =>
        cases g with
        | a i =>
          cases i with
          | zero => exact False.elim (hs.1 (by simpa [vertex] using hq.symm))
          | succ i => exact Prod.ext (congrArg (·, none) hq) hh
        | b i =>
          cases i with
          | zero => exact False.elim (hs.2 (by simpa [vertex] using hq.symm))
          | succ i => exact Prod.ext (congrArg (·, none) hq) hh
        | c i => exact Prod.ext (congrArg (·, none) hq) hh
        | d i => exact Prod.ext (congrArg (·, none) hq) hh
      | x n U => exact Prod.ext (congrArg (·, none) hq) hh
      | y n U => exact Prod.ext (congrArg (·, none) hq) hh
  · change encode T (p.map Prod.snd ++ [pendingLiteral b]) = ((q, some b), p)
    rw [encode_append_pending, he, hh]

/-! ## Projection to paths from the distinguished vertex -/

abbrev PathAlgebra (T : Finset Let163) := FA (ZMod 2) (Edges (TowerLabel T))

open Classical in
/-- Keep only the edge monomials running from the start vertex to a given endpoint. -/
noncomputable def trailCut (q : Vertex (TowerLabel T)) :
    PathAlgebra T →ₗ[ZMod 2] PathAlgebra T :=
  let e := MonoidAlgebra.coeffLinearEquiv (ZMod 2) (M := FreeMonoid (Edges (TowerLabel T)))
  e.symm.toLinearMap ∘ₗ
    (Finsupp.supported (ZMod 2) (ZMod 2) {w : FreeMonoid (Edges (TowerLabel T)) | Trail T .start w.toList q}).subtype ∘ₗ
    Finsupp.restrictDom (ZMod 2) (ZMod 2) {w : FreeMonoid (Edges (TowerLabel T)) | Trail T .start w.toList q} ∘ₗ
    e.toLinearMap

lemma trailCut_single (q : Vertex (TowerLabel T))
    (w : FreeMonoid (Edges (TowerLabel T))) (c : ZMod 2) :
    trailCut T q (MonoidAlgebra.single w c) =
      @ite _ (Trail T .start w.toList q) (Classical.propDecidable _)
        (MonoidAlgebra.single w c) 0 := by
  classical
  apply MonoidAlgebra.coeff_injective
  change Finsupp.filter (fun v => Trail T .start v.toList q) (Finsupp.single w c) = _
  by_cases h : Trail T .start w.toList q
  · rw [ite_eq_left h, MonoidAlgebra.coeff_single]
    exact Finsupp.filter_single_of_pos _ h
  · rw [ite_eq_right h]
    exact Finsupp.filter_single_of_neg _ h

lemma trailCut_mul_single {q r : Vertex (TowerLabel T)}
    {w : FreeMonoid (Edges (TowerLabel T))} (hw : Trail T q w.toList r)
    (c : ZMod 2) (x : PathAlgebra T) :
    trailCut T r (x * MonoidAlgebra.single w c) =
      trailCut T q x * MonoidAlgebra.single w c := by
  classical
  induction x using MonoidAlgebra.induction_on with
  | of u =>
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, trailCut_single,
      FreeMonoid.toList_mul, trail_append_iff T hw, trailCut_single]
    by_cases h : Trail T .start (FreeMonoid.toList u) q <;>
      simp [h, MonoidAlgebra.single_mul_single]
  | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, add_mul]
  | smul c x hx => rw [smul_mul_assoc, map_smul, hx, map_smul, smul_mul_assoc]

/-- A polynomial whose individual monomials are valid connecting paths
cannot repair an invalid prefix. -/
lemma trailCut_mul {q r : Vertex (TowerLabel T)} {y : PathAlgebra T}
    (hy : ∀ w ∈ y.coeff.support, Trail T q w.toList r) (x : PathAlgebra T) :
    trailCut T r (x * y) = trailCut T q x * y := by
  classical
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single y]
  conv_rhs => rw [← MonoidAlgebra.sum_coeff_single y]
  simp only [Finsupp.sum, Finset.mul_sum, map_sum]
  exact Finset.sum_congr rfl (fun w hw => trailCut_mul_single T (hy w hw) _ _)

open _root_.Matrix in
/-- Entrywise path projection commutes with right multiplication by a matrix
whose entries contain only trails between their respective endpoints. -/
lemma trailCut_vecMul {I : Type*} [Fintype I] (endpoint : I → Vertex (TowerLabel T))
    (v : I → PathAlgebra T) (A : Matrix I I (PathAlgebra T))
    (hA : ∀ i j w, w ∈ (A i j).coeff.support →
      Trail T (endpoint i) w.toList (endpoint j)) :
    (fun j => trailCut T (endpoint j) ((v ᵥ* A) j)) =
      (fun i => trailCut T (endpoint i) (v i)) ᵥ* A := by
  funext j
  simp only [Matrix.vecMul, dotProduct, map_sum]
  exact Finset.sum_congr rfl fun i _ => trailCut_mul T (hA i j) (v i)

/-! ## Literal transitions

For a pending state, compute the effect of a literal on the delayed
letter using the existing quadratic rewrite. The prefix is represented
by its endpoint and is never read or changed.
-/

open Classical in
noncomputable def localAppend (s : BufferState (TowerLabel T)) (a : Let163) : V163 :=
  match s.2 with
  | none => if follow T s.1 a then e163 [a] else 0
  | some b => if retained T a then act163 (pendingLiteral b) [a] else 0

lemma localAppend_ordinary (q : Vertex (TowerLabel T)) {a : Let163} (ha : follow T q a) :
    localAppend T (q, none) a = e163 [a] := by
  simp [localAppend, ha]

lemma localAppend_pending (q : Vertex (TowerLabel T)) (b : Bool) {a : Let163}
    (ha : retained T a) :
    localAppend T (q, some b) a = act163 (pendingLiteral b) [a] := by
  simp [localAppend, ha]

lemma localAppend_normal (s : BufferState (TowerLabel T)) (a : Let163) :
    localAppend T s a ∈ wordsSat163 Normal := by
  classical
  rcases s with ⟨q, _ | b⟩
  · change (if follow T q a then e163 [a] else 0) ∈ _
    split
    · exact e163_mem_wordsSat163 (List.IsChain.singleton _)
    · exact zero_mem _
  · change (if retained T a then act163 (pendingLiteral b) [a] else 0) ∈ _
    split
    · exact act_mem_normal _ (List.IsChain.singleton _)
    · exact zero_mem _

def StartsLeft (w : List Let163) : Prop :=
  ∃ l t, w = l :: t ∧ ∃ i, l = LA163 i ∨ l = LB163 i

lemma pending_support_starts_left (b : Bool) (a : Let163) :
    act163 (pendingLiteral b) [a] ∈ wordsSat163 StartsLeft := by
  by_cases hk : kill163 (pendingLiteral b) a
  · rw [act163_cons_of_kill [] hk]
    exact zero_mem _
  · rw [act163_cons_of_not_kill [] hk]
    refine add_mem ?_ ?_
    · apply e163_mem_wordsSat163
      exact ⟨_, _, rfl, 0, by cases b <;> simp [pendingLiteral]⟩
    · unfold corr163
      split
      · exact Submodule.sum_mem _ fun p _ =>
          e163_mem_wordsSat163 ⟨_, _, rfl, p.1, Or.inl rfl⟩
      · exact add_mem
          (Submodule.sum_mem _ fun p _ =>
            e163_mem_wordsSat163 ⟨_, _, rfl, p.1, Or.inl rfl⟩)
          (Submodule.sum_mem _ fun p _ =>
            e163_mem_wordsSat163 ⟨_, _, rfl, p.1, Or.inr rfl⟩)
      · exact Submodule.sum_mem _ fun p _ =>
          e163_mem_wordsSat163 ⟨_, _, rfl, p.1, Or.inr rfl⟩
      · exact zero_mem _

lemma normal_pending_suffix (u : List Let163) (b : Bool) (a : Let163)
    (hu : Normal (u ++ [pendingLiteral b])) :
    act163 (pendingLiteral b) [a] ∈ wordsSat163 (fun w => Normal (u ++ w)) := by
  have hnormal := act_mem_normal (pendingLiteral b) (List.IsChain.singleton a)
  have hleft := pending_support_starts_left b a
  rw [Finsupp.mem_supported] at hnormal hleft ⊢
  intro w hw
  refine hu.left_of_append.append (hnormal hw) ?_
  intro x hx y hy
  obtain ⟨q, l, rfl, i, he⟩ := hleft hw
  rw [List.head?_cons, Option.mem_some_iff] at hy
  subst y
  have hallow := (List.isChain_append.1 hu).2.2 x hx (pendingLiteral b) (by simp)
  cases b <;> rcases he with rfl | rfl
  · exact ((allowed_left_replace x 0 i).1).1 hallow
  · exact ((allowed_left_replace x 0 i).2.1).1 hallow
  · exact ((allowed_left_replace x 0 i).2.2.2).1 hallow
  · exact ((allowed_left_replace x 0 i).2.2.1).1 hallow

lemma Phi_mul_pending (u : List Let163) (b : Bool) (a : Let163)
    (hu : Normal (u ++ [pendingLiteral b])) :
    Phi163 (word163 (u ++ [pendingLiteral b]) * rep163 a) =
      prependWords u (act163 (pendingLiteral b) [a]) := by
  rw [← show word163 [a] = rep163 a by simp, ← word_append, List.append_assoc]
  exact Phi_append_literal_of_normal_support u (pendingLiteral b) a
    (normal_pending_suffix u b a hu)

lemma Phi_mul_ordinary (u : List Let163) (a : Let163)
    (hu : Normal u) (hfollow : ∀ b ∈ u.getLast?, Allowed b a) :
    Phi163 (word163 u * rep163 a) = e163 (u ++ [a]) := by
  rw [← show word163 [a] = rep163 a by simp, ← word_append]
  apply Phi_word_of_normal
  exact hu.append (List.IsChain.singleton _) (by
    intro b hb c hc
    simp only [List.head?_cons, Option.mem_some_iff] at hc
    subst c
    exact hfollow b hb)

lemma Phi_mul_ordinary_forbidden (u : List Let163) (a b : Let163)
    (h : u.getLast? = some b) (hk : kill163 b a) :
    Phi163 (word163 u * rep163 a) = 0 := by
  have he : u.dropLast ++ [b] = u := by
    have hu : u ≠ [] := by
      intro he
      simp [he] at h
    rw [List.getLast?_eq_some_getLast hu] at h
    rw [← Option.some.inj h, List.dropLast_append_getLast]
  rw [← he, word_append, word163_cons, word163_nil, mul_one, mul_assoc,
    rep163_mul_of_kill hk, mul_zero, Phi163_zero]

/-- Encode a weighted path in a single column. -/
noncomputable def pathRow (a : BufferState (TowerLabel T) × List (Edges (TowerLabel T)))
    (c : ZMod 2) : BufferState (TowerLabel T) → PathAlgebra T := by
  classical
  exact Pi.single a.1 (MonoidAlgebra.single (FreeMonoid.ofList a.2) c)

lemma pathRow_at (a : BufferState (TowerLabel T) × List (Edges (TowerLabel T))) (c : ZMod 2) :
    pathRow T a c a.1 = MonoidAlgebra.single (FreeMonoid.ofList a.2) c := by
  classical
  simp [pathRow]

open _root_.Matrix in
lemma pathRow_vecMul (s : BufferState (TowerLabel T)) (p : List (Edges (TowerLabel T)))
    (c : ZMod 2)
    (A : Matrix (BufferState (TowerLabel T)) (BufferState (TowerLabel T)) (PathAlgebra T)) :
    pathRow T (s, p) c ᵥ* A = fun i => MonoidAlgebra.single (FreeMonoid.ofList p) c * A s i := by
  classical
  exact Matrix.single_vecMul A s _

lemma prepend_pathRow (p : List (Edges (TowerLabel T)))
    (s : BufferState (TowerLabel T)) (q : List (Edges (TowerLabel T))) (c d : ZMod 2) :
    (fun i => MonoidAlgebra.single (FreeMonoid.ofList p) c * pathRow T (s, q) d i) =
      pathRow T (s, p ++ q) (c * d) := by
  classical
  funext i
  by_cases h : i = s
  · subst i
    simp [pathRow, MonoidAlgebra.single_mul_single, FreeMonoid.ofList_append]
  · simp [pathRow, h]

/-- The matrix of an individual retained literal, before restricting the
index type to reachable states. -/
noncomputable def literalMatrix (a : Let163) :
    Matrix (BufferState (TowerLabel T)) (BufferState (TowerLabel T)) (PathAlgebra T) :=
  fun s => (localAppend T s a).sum fun w c => pathRow T (encodeFrom T s.1 w) c

/-- Encode the coordinates of a normal-word vector as one matrix row. -/
noncomputable def encodedRow : V163 →ₗ[ZMod 2] BufferState (TowerLabel T) → PathAlgebra T :=
  Finsupp.linearCombination (ZMod 2) (fun w => pathRow T (encode T w) 1)

lemma encodedRow_basis (w : List Let163) :
    encodedRow T (e163 w) = pathRow T (encode T w) 1 := by
  simp [encodedRow]

lemma literalMatrix_ordinary (q : Vertex (TowerLabel T)) {a : Let163} (ha : follow T q a) :
    literalMatrix T a (q, none) = pathRow T (encodeFrom T q [a]) 1 := by
  classical
  rw [literalMatrix, localAppend_ordinary T q ha]
  exact Finsupp.sum_single_index (by simp [pathRow])

/-- Recover word coordinates from paths in a fixed column. -/
noncomputable def decodeColumn (s : BufferState (TowerLabel T)) :
    PathAlgebra T →ₗ[ZMod 2] V163 :=
  Finsupp.linearCombination (ZMod 2) (fun w => e163 (decode T s w.toList)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv (ZMod 2)).toLinearMap

lemma decodeColumn_single (s : BufferState (TowerLabel T))
    (w : FreeMonoid (Edges (TowerLabel T))) (c : ZMod 2) :
    decodeColumn T s (MonoidAlgebra.single w c) = c • e163 (decode T s w.toList) := by
  simp [decodeColumn, MonoidAlgebra.coeff_single]

/-- Decode a row by summing the word coordinates recovered from its columns. -/
noncomputable def decodeRow : (BufferState (TowerLabel T) → PathAlgebra T) →ₗ[ZMod 2] V163 := by
  classical
  exact ∑ s, (decodeColumn T s).comp (LinearMap.proj s)

lemma decodeRow_apply (v : BufferState (TowerLabel T) → PathAlgebra T) :
    decodeRow T v =
      @Finset.sum _ _ _ (@Finset.univ _ (by classical infer_instance))
        (fun s => decodeColumn T s (v s)) := by
  classical
  simp [decodeRow]

lemma decodeRow_pathRow (a : BufferState (TowerLabel T) × List (Edges (TowerLabel T)))
    (c : ZMod 2) : decodeRow T (pathRow T a c) = c • e163 (decode T a.1 a.2) := by
  classical
  rw [decodeRow_apply, Finset.sum_eq_single_of_mem a.1 (Finset.mem_univ _) ]
  · rw [pathRow_at, decodeColumn_single, FreeMonoid.toList_ofList]
  · intro s _ h
    simp [pathRow, h]

lemma decodeRow_encodedRow (v : V163) : decodeRow T (encodedRow T v) = v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, map_add, hv, hw]
  | single w c =>
    rw [← Finsupp.smul_single_one, map_smul, encodedRow_basis, map_smul,
      decodeRow_pathRow, decode_encode, one_smul]

lemma encodedRow_injective : Function.Injective (encodedRow T) :=
  Function.LeftInverse.injective (decodeRow_encodedRow T)

/-- A monomial in a coherent column is a distinguished row when its
path starts at the start vertex and ends at the column's underlying vertex. -/
lemma encodedRow_decodePath {s : BufferState (TowerLabel T)} (hs : Coherent T s)
    {w : List (Edges (TowerLabel T))} (hw : Trail T .start w s.1) (c : ZMod 2) :
    encodedRow T (c • e163 (decode T s w)) = pathRow T (s, w) c := by
  classical
  rw [map_smul, encodedRow_basis, encode_of_trail T hs hw]
  funext i
  by_cases h : i = s
  · subst i
    simp [pathRow, MonoidAlgebra.smul_single]
  · simp [pathRow, h]

open _root_.Matrix in
lemma encoded_pending_mul (u : List Let163) (b : Bool) {a : Let163}
    (ha : retained T a) (hn : Normal (u ++ [pendingLiteral b])) :
    encodedRow T (Phi163 (word163 (u ++ [pendingLiteral b]) * rep163 a)) =
      encodedRow T (e163 (u ++ [pendingLiteral b])) ᵥ* literalMatrix T a := by
  classical
  rw [Phi_mul_pending u b a hn, encodedRow_basis, encode_append_pending,
    pathRow_vecMul]
  unfold literalMatrix
  rw [localAppend_pending T _ b ha]
  let v := act163 (pendingLiteral b) [a]
  change encodedRow T (prependWords u v) = _
  conv_lhs => rw [← Finsupp.sum_single v]
  simp only [Finsupp.sum, map_sum]
  funext j
  simp only [Finset.sum_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w hw
  rw [← Finsupp.smul_single_one, map_smul, prependWords_basis, map_smul,
    encodedRow_basis, Pi.smul_apply]
  have hp := pending_support_starts_left b a
  rw [Finsupp.mem_supported] at hp
  have hne : w ≠ [] := by
    obtain ⟨l, t, rfl, _⟩ := hp hw
    simp
  have he := congrFun (prepend_pathRow T (path T .start u)
    (encodeFrom T (u.getLast?.elim .start (vertex T)) w).1
    (encodeFrom T (u.getLast?.elim .start (vertex T)) w).2 1 (v w)) j
  rw [one_mul] at he
  rw [show encode T (u ++ w) = _ from encodeFrom_append T .start u w hne]
  rw [he]
  by_cases h : j = (encodeFrom T (u.getLast?.elim .start (vertex T)) w).1
  · subst j
    simp [pathRow, MonoidAlgebra.smul_single]
  · simp [pathRow, h]

lemma encode_ordinary {u : List Let163}
    (h : ∀ b ∈ u.getLast?, b ≠ LA163 0 ∧ b ≠ LB163 0) :
    encode T u = ((u.getLast?.elim .start (vertex T), none), path T .start u) := by
  unfold encode encodeFrom
  split
  · rename_i he
    have hu : u = [] := by simpa using congrArg List.reverse he
    subst u
    rfl
  · rename_i a l he
    have hu : u = l.reverse ++ [a] := by simpa using congrArg List.reverse he
    have hl : u.getLast? = some a := by simp [hu]
    have ha := h a (by simp [hl])
    rw [hl]
    cases a with
    | g g =>
      cases g with
      | a i =>
        cases i with
        | zero => exact False.elim (ha.1 rfl)
        | succ _ => rfl
      | b i =>
        cases i with
        | zero => exact False.elim (ha.2 rfl)
        | succ _ => rfl
      | c _ | d _ => rfl
    | x _ _ | y _ _ => rfl

open _root_.Matrix in
lemma encoded_ordinary_mul (u : List Let163) {a : Let163}
    (ha : retained T a) (hn : Normal u)
    (hr : ∀ b ∈ u, retained T b)
    (ho : ∀ b ∈ u.getLast?, b ≠ LA163 0 ∧ b ≠ LB163 0) :
    encodedRow T (Phi163 (word163 u * rep163 a)) =
      encodedRow T (e163 u) ᵥ* literalMatrix T a := by
  classical
  let q := u.getLast?.elim .start (vertex T)
  rw [encodedRow_basis, encode_ordinary T ho, pathRow_vecMul]
  change _ = fun j => _ * literalMatrix T a (q, none) j
  by_cases hf : follow T q a
  · have hf' : ∀ b ∈ u.getLast?, Allowed b a := by
      intro b hb
      have e : u.getLast? = some b := Option.mem_def.mp hb
      have hbu : b ∈ u := List.mem_of_getLast? e
      have eq : q = vertex T b := by simp [q, e]
      exact ((follow_vertex T (hr b hbu)).1 (eq ▸ hf)).2
    rw [Phi_mul_ordinary u a hn hf', encodedRow_basis,
      literalMatrix_ordinary T q hf]
    rw [show encode T (u ++ [a]) = _ from encodeFrom_append T .start u [a] (by simp)]
    exact (by
      simpa only [mul_one] using
        (prepend_pathRow T (path T .start u) (encodeFrom T q [a]).1
          (encodeFrom T q [a]).2 1 1).symm)
  · obtain ⟨b, hb⟩ : ∃ b, u.getLast? = some b := by
      cases he : u.getLast? with
      | none => exact False.elim (hf (by simp [q, he, follow, ha]))
      | some b => exact ⟨b, rfl⟩
    have hbu : b ∈ u := List.mem_of_getLast? hb
    have eq : q = vertex T b := by simp [q, hb]
    have hk : kill163 b a := by
      by_contra nh
      apply hf
      rw [eq]
      apply (follow_vertex T (hr b hbu)).2
      refine ⟨ha, nh, ?_⟩
      have h := ho b (by simp [hb])
      cases b with
      | g g => cases g with
        | a i => exact leading_pos_a i (by rintro rfl; exact h.1 rfl) a
        | b i => exact leading_pos_b i (by rintro rfl; exact h.2 rfl) a
        | c _ | d _ => cases a <;> simp [leading]
      | x _ _ | y _ _ => cases a <;> simp [leading]
    rw [Phi_mul_ordinary_forbidden u a b hb hk, map_zero]
    funext j
    simp [literalMatrix, localAppend, hf, q]

open _root_.Matrix in
lemma encoded_word_mul {u : List Let163} {a : Let163}
    (ha : retained T a) (hn : Normal u) (hr : ∀ b ∈ u, retained T b) :
    encodedRow T (Phi163 (word163 u * rep163 a)) =
      encodedRow T (e163 u) ᵥ* literalMatrix T a := by
  by_cases ho : ∀ b ∈ u.getLast?, b ≠ LA163 0 ∧ b ≠ LB163 0
  · exact encoded_ordinary_mul T u ha hn hr ho
  · push Not at ho
    obtain ⟨b, hb, h⟩ := ho
    have e : u.getLast? = some b := Option.mem_def.mp hb
    have eu : u = u.dropLast ++ [b] := by
      have hn : u ≠ [] := by rintro rfl; simp at e
      rw [List.getLast?_eq_some_getLast hn] at e
      rw [← Option.some.inj e, List.dropLast_append_getLast]
    by_cases he : b = LA163 0
    · rw [eu, he] at hn ⊢
      exact encoded_pending_mul T u.dropLast false ha hn
    · rw [eu, h he] at hn ⊢
      exact encoded_pending_mul T u.dropLast true ha hn

/-- A state is reachable if a retained normal word encodes to it. -/
def Reachable (s : BufferState (TowerLabel T)) : Prop :=
  ∃ w, Normal w ∧ (∀ a ∈ w, retained T a) ∧ (encode T w).1 = s

def GoodWord (w : List Let163) : Prop := Normal w ∧ ∀ a ∈ w, retained T a

lemma support_good {x : R_163} (hx : x ∈ retainedSubring T)
    {w : List Let163} (hw : w ∈ (Phi163 x).support) : GoodWord T w :=
  ⟨(Finsupp.mem_supported _ _).1 (Phi_mem_normal x) hw,
    (retained_iff_clear T w).2 ((Finsupp.mem_supported (ZMod 2) _).1 hx hw)⟩

lemma sum_words {x : R_163} :
    x = ∑ w ∈ (Phi163 x).support, word163 w := by
  conv_lhs => rw [← sec163_Phi163 x, ← Finsupp.sum_single (Phi163 x)]
  simp only [Finsupp.sum, map_sum]
  apply Finset.sum_congr rfl
  intro w hw
  rw [show Phi163 x w = 1 from by
    have h := Finsupp.mem_support_iff.mp hw
    revert h
    generalize Phi163 x w = c
    decide +revert]
  exact sec163_e163 w

lemma encodedRow_sum_support (v : V163) :
    encodedRow T v = ∑ w ∈ v.support, pathRow T (encode T w) (v w) := by
  conv_lhs => rw [← Finsupp.sum_single v]
  simp only [Finsupp.sum, map_sum]
  apply Finset.sum_congr rfl
  intro w hw
  rw [← Finsupp.smul_single_one, map_smul, encodedRow_basis]
  funext j
  classical
  by_cases h : j = (encode T w).1
  · subst j
    simp [pathRow, MonoidAlgebra.smul_single]
  · simp [pathRow, h]

lemma encoded_support {x : R_163} (hx : x ∈ retainedSubring T)
    {s : BufferState (TowerLabel T)} {p : FreeMonoid (Edges (TowerLabel T))}
    (hp : p ∈ (encodedRow T (Phi163 x) s).coeff.support) :
    Reachable T s ∧ Trail T .start p.toList s.1 := by
  classical
  have hp' := Finsupp.mem_support_iff.mp hp
  rw [encodedRow_sum_support] at hp'
  simp only [Finset.sum_apply, MonoidAlgebra.coeff_sum] at hp'
  change (FunLike.evalAddMonoidHom (FreeMonoid (Edges (TowerLabel T)) →₀ ZMod 2) p) (∑ w ∈ (Phi163 x).support,
    (pathRow T (encode T w) (Phi163 x w) s).coeff) ≠ 0 at hp'
  rw [map_sum] at hp'
  simp only [FunLike.evalAddMonoidHom_apply] at hp'
  by_contra h
  apply hp'
  apply Finset.sum_eq_zero
  intro w hw
  have hg := support_good T hx hw
  by_cases hs : s = (encode T w).1
  · subst s
    rw [pathRow_at, MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne]
    intro he
    apply h
    subst p
    exact ⟨⟨w, hg.1, hg.2, rfl⟩, trail_encode T hg.2 hg.1⟩
  · simp [pathRow, hs]

lemma retainedWord_mem {w : List Let163} (hw : ∀ a ∈ w, retained T a) :
    word163 w ∈ retainedSubring T := by
  change Phi163 (word163 w) ∈ wordsSat163 _
  rw [Finsupp.mem_supported]
  intro l hl
  have he := rho_word_basis_positions_of_ne_zero (discard T) w [] l
    (Finsupp.mem_support_iff.mp hl)
  simp only [positions, List.map_nil, List.append_nil] at he
  change Clear (positions (discard T) l)
  simp only [positions, he]
  exact (retained_iff_clear T w).1 hw

open _root_.Matrix in
lemma encodedRing_mul {x : R_163} (hx : x ∈ retainedSubring T) {a : Let163}
    (ha : retained T a) :
    encodedRow T (Phi163 (x * rep163 a)) =
      encodedRow T (Phi163 x) ᵥ* literalMatrix T a := by
  nth_rw 1 2 [sum_words (x := x)]
  simp only [Finset.sum_mul, Phi163_sum, map_sum, sum_vecMul]
  apply Finset.sum_congr rfl
  intro w hw
  have hg := support_good T hx hw
  change encodedRow T (Phi163 (word163 w * rep163 a)) =
    encodedRow T (Phi163 (word163 w)) ᵥ* literalMatrix T a
  rw [Phi_word_of_normal hg.1]
  exact encoded_word_mul T ha hg.1 hg.2

theorem reach_start : Reachable T (.start, none) :=
  ⟨[], List.IsChain.nil, by simp, rfl⟩

lemma coherent_encode {w : List Let163} (hw : GoodWord T w) :
    Coherent T (encode T w).1 := by
  by_cases ho : ∀ b ∈ w.getLast?, b ≠ LA163 0 ∧ b ≠ LB163 0
  · rw [encode_ordinary T ho]
    cases e : w.getLast? with
    | none => simp [Coherent]
    | some b =>
      have hb := ho b (by simp [e])
      change vertex T b ≠ .aZero ∧ vertex T b ≠ .bZero
      classical
      cases b with
      | g g =>
        cases g with
        | a i => cases i with
          | zero => exact False.elim (hb.1 rfl)
          | succ _ => simp [vertex]
        | b i => cases i with
          | zero => exact False.elim (hb.2 rfl)
          | succ _ => simp [vertex]
        | c _ | d _ => simp [vertex]
      | x _ _ | y _ _ => simp only [vertex]; split <;> simp
  · push Not at ho
    obtain ⟨b, hb, h⟩ := ho
    have e : w.getLast? = some b := Option.mem_def.mp hb
    have eu : w = w.dropLast ++ [b] := by
      have hn : w ≠ [] := by rintro rfl; simp at e
      rw [List.getLast?_eq_some_getLast hn] at e
      rw [← Option.some.inj e, List.dropLast_append_getLast]
    have he : ∃ z, b = pendingLiteral z := by
      by_cases he : b = LA163 0
      · exact ⟨false, he⟩
      · exact ⟨true, h he⟩
    obtain ⟨z, rfl⟩ := he
    rw [eu, encode_append_pending, Coherent]
    have hz := hw.2 (pendingLiteral z) (List.mem_of_getLast? e)
    cases hl : w.dropLast.getLast? with
    | none => exact ⟨hz, trivial⟩
    | some a =>
      have ha : a ∈ w := by
        have hm := List.mem_of_getLast? hl
        exact eu.symm ▸ List.mem_append_left [pendingLiteral z] hm
      apply (follow_vertex T (hw.2 a ha)).2
      refine ⟨hz, ?_⟩
      have hn := hw.1
      rw [eu] at hn
      exact (List.isChain_append.1 hn).2.2 a (by simp [hl])
        (pendingLiteral z) (by simp)

lemma trail_right_of_append {q r t : Vertex (TowerLabel T)}
    {u v : List (Edges (TowerLabel T))} (h : Trail T q (u ++ v) t)
    (hu : Trail T q u r) : Trail T r v t := by
  induction u generalizing q with
  | nil =>
    change q = r at hu
    subst q
    exact h
  | cons e u ih =>
    rcases e with ⟨s,b⟩
    exact ih h.2.2 hu.2.2

open _root_.Matrix in
lemma literal_support {i j : BufferState (TowerLabel T)} (hi : Reachable T i)
    {a : Let163} (ha : retained T a) {p : FreeMonoid (Edges (TowerLabel T))}
    (hp : p ∈ (literalMatrix T a i j).coeff.support) :
    Reachable T j ∧ Trail T i.1 p.toList j.1 := by
  obtain ⟨w, hn, hr, rfl⟩ := hi
  let q := (encode T w).2
  have he := congrFun (encoded_word_mul T ha hn hr) j
  rw [encodedRow_basis] at he
  conv_rhs at he => rw [show encode T w = ((encode T w).1, q) from rfl, pathRow_vecMul]
  have hk : FreeMonoid.ofList q * p ∈
      (encodedRow T (Phi163 (word163 w * rep163 a)) j).coeff.support := by
    rw [Finsupp.mem_support_iff, he, MonoidAlgebra.coeff_single_mul_mul, one_mul]
    exact Finsupp.mem_support_iff.mp hp
  have hx : word163 w * rep163 a ∈ retainedSubring T :=
    (retainedSubring T).mul_mem (retainedWord_mem T hr)
      (by simpa only [word163_cons, word163_nil, mul_one] using
        retainedWord_mem T (w := [a]) (by simpa))
  obtain ⟨hj, ht⟩ := encoded_support T hx hk
  rw [FreeMonoid.toList_mul, FreeMonoid.toList_ofList] at ht
  refine ⟨hj, ?_⟩
  exact trail_right_of_append T ht (trail_encode T hr hn)

abbrev Live := {s : BufferState (TowerLabel T) // Reachable T s}

noncomputable local instance liveDecidableEq : DecidableEq (Live T) := Classical.decEq _

noncomputable local instance liveFintype : Fintype (Live T) := Fintype.ofFinite _

abbrev Input := {a : Let163 // retained T a}

noncomputable def evalRetained :
    FreeAlgebra (ZMod 2) (Input T) →+* retainedSubring T :=
  let f := FreeAlgebra.lift (ZMod 2) (fun a : Input T => rep163 a.val)
  f.toRingHom.codRestrict (retainedSubring T) (by
    intro w
    change f w ∈ retainedSubring T
    induction w using FreeAlgebra.induction with
    | grade0 c =>
      fin_cases c
      · change f (algebraMap _ _ 0) ∈ _
        simpa only [map_zero] using (retainedSubring T).zero_mem
      · change f (algebraMap _ _ 1) ∈ _
        simpa only [map_one] using (retainedSubring T).one_mem
    | grade1 a =>
      simpa only [f, FreeAlgebra.lift_ι_apply, word163_cons, word163_nil, mul_one] using
        (retainedWord_mem T (w := [a.val]) (by simpa using a.property))
    | mul x y hx hy => simpa using (retainedSubring T).mul_mem hx hy
    | add x y hx hy => simpa using (retainedSubring T).add_mem hx hy)

@[simp] lemma evalRetained_ι (a : Input T) :
    (evalRetained T (FreeAlgebra.ι (ZMod 2) a)).val = rep163 a.val := by
  simp [evalRetained]

lemma evalRetained_surjective : Function.Surjective (evalRetained T) := by
  classical
  have hword (w : List Let163) (hw : ∀ a ∈ w, retained T a) :
      ∃ z, (evalRetained T z).val = word163 w := by
    induction w with
    | nil => exact ⟨1, by simp⟩
    | cons a w ih =>
      have ha := hw a (by simp)
      obtain ⟨z, hz⟩ := ih (fun b hb => hw b (List.mem_cons_of_mem _ hb))
      exact ⟨FreeAlgebra.ι (ZMod 2) ⟨a, ha⟩ * z, by simp [hz]⟩
  intro x
  have h (w : {w // w ∈ (Phi163 x.val).support}) :
      ∃ z, (evalRetained T z).val = word163 w :=
    hword w.val (support_good T x.property w.property).2
  choose z hz using h
  refine ⟨∑ w : {w // w ∈ (Phi163 x.val).support}, z w, Subtype.ext ?_⟩
  change (retainedSubring T).subtype (evalRetained T (∑ w, z w)) = x.val
  simp only [map_sum, Subring.subtype_apply, hz]
  rw [← Finset.sum_subtype (Phi163 x.val).support (p := (· ∈ (Phi163 x.val).support))
    (by simp)]
  exact sum_words.symm

noncomputable def liveMatrix (a : Input T) :
    Matrix (Live T) (Live T) (PathAlgebra T) :=
  fun i j => literalMatrix T a.val i.val j.val

noncomputable def evalMatrix :
    FreeAlgebra (ZMod 2) (Input T) →ₐ[ZMod 2] Matrix (Live T) (Live T) (PathAlgebra T) := by
  classical
  exact FreeAlgebra.lift (ZMod 2) (liveMatrix T)

noncomputable def liveRow (x : retainedSubring T) (i : Live T) : PathAlgebra T :=
  encodedRow T (Phi163 x.val) i.val

@[simp] lemma liveRow_zero : liveRow T 0 = 0 := by
  funext i
  simp [liveRow, Phi163_zero]

@[simp] lemma liveRow_add (x y : retainedSubring T) :
    liveRow T (x + y) = liveRow T x + liveRow T y := by
  funext i
  simp [liveRow, Phi_add]

lemma liveRow_injective : Function.Injective (liveRow T) := by
  intro x y h
  apply Subtype.ext
  apply Phi_inj
  apply encodedRow_injective T
  funext i
  by_cases hi : Reachable T i
  · exact congrFun h ⟨i, hi⟩
  · have hz (z : retainedSubring T) : encodedRow T (Phi163 z.val) i = 0 := by
      apply MonoidAlgebra.coeff_injective
      ext p
      by_contra hne
      apply hi
      exact (encoded_support T z.property (Finsupp.mem_support_iff.mpr
        (by simpa using hne))).1
    rw [hz x, hz y]

open _root_.Matrix in
lemma liveRow_mul_literal (x : retainedSubring T) (a : Input T) :
    liveRow T (x * evalRetained T (FreeAlgebra.ι (ZMod 2) a)) =
      liveRow T x ᵥ* liveMatrix T a := by
  classical
  funext j
  change encodedRow T (Phi163 (x.val * (evalRetained T (FreeAlgebra.ι (ZMod 2) a)).val))
      j.val = _
  rw [evalRetained_ι, encodedRing_mul T x.property a.property]
  simp only [vecMul, dotProduct, liveRow, liveMatrix]
  rw [← Finset.sum_filter_add_sum_filter_not (p := Reachable T) Finset.univ,
    Finset.sum_subtype _ (p := Reachable T) (by simp)]
  suffices (∑ i ∈ Finset.univ.filter (fun i => ¬ Reachable T i),
      encodedRow T (Phi163 x.val) i * literalMatrix T a.val i j.val) = 0 by rw [this, add_zero]
  apply Finset.sum_eq_zero
  intro i hi
  have hz : encodedRow T (Phi163 x.val) i = 0 := by
    apply MonoidAlgebra.coeff_injective
    ext p
    by_contra hne
    exact (Finset.mem_filter.1 hi).2
      (encoded_support T x.property (Finsupp.mem_support_iff.mpr (by simpa using hne))).1
  rw [hz, zero_mul]

open _root_.Matrix in
lemma liveRow_mul_eval (x : retainedSubring T) (z : FreeAlgebra (ZMod 2) (Input T)) :
    liveRow T (x * evalRetained T z) = liveRow T x ᵥ* evalMatrix T z := by
  classical
  induction z using FreeAlgebra.induction generalizing x with
  | grade0 c =>
    fin_cases c
    · change liveRow T (x * evalRetained T (algebraMap _ _ 0)) =
        liveRow T x ᵥ* evalMatrix T (algebraMap _ _ 0)
      simp
    · change liveRow T (x * evalRetained T (algebraMap _ _ 1)) =
        liveRow T x ᵥ* evalMatrix T (algebraMap _ _ 1)
      simp
  | grade1 a => simpa [evalMatrix] using liveRow_mul_literal T x a
  | add a b ha hb => simp [map_add, mul_add, ha, hb, vecMul_add]
  | mul a b ha hb => simp only [map_mul, ← mul_assoc, hb, ha, vecMul_vecMul]

noncomputable def liveStart : Live T := ⟨(.start, none), reach_start T⟩

open _root_.Matrix in
lemma liveRow_word_vecMul {w : List Let163} (hw : GoodWord T w)
    (A : Matrix (Live T) (Live T) (PathAlgebra T)) :
    liveRow T ⟨word163 w, retainedWord_mem T hw.2⟩ ᵥ* A =
      fun j => MonoidAlgebra.single (FreeMonoid.ofList (encode T w).2) 1 *
        A ⟨(encode T w).1, ⟨w, hw.1, hw.2, rfl⟩⟩ j := by
  classical
  have he : liveRow T ⟨word163 w, retainedWord_mem T hw.2⟩ =
      Pi.single (⟨(encode T w).1, ⟨w, hw.1, hw.2, rfl⟩⟩ : Live T)
        (MonoidAlgebra.single (FreeMonoid.ofList (encode T w).2) 1) := by
    funext i
    change encodedRow T (Phi163 (word163 w)) i.val = _
    rw [Phi_word_of_normal hw.1, encodedRow_basis]
    by_cases e : i.val = (encode T w).1
    · have ei : i = (⟨(encode T w).1, ⟨w, hw.1, hw.2, rfl⟩⟩ : Live T) :=
        Subtype.ext e
      subst i
      rw [pathRow_at, Pi.single_eq_same]
    · simp [pathRow, e, show i ≠ (⟨(encode T w).1, ⟨w, hw.1, hw.2, rfl⟩⟩ : Live T)
        from fun h => e (congrArg Subtype.val h)]
  rw [he, Matrix.single_vecMul]
  rfl

open _root_.Matrix in
lemma evalMatrix_eq_of_eval_eq {a b : FreeAlgebra (ZMod 2) (Input T)}
    (h : evalRetained T a = evalRetained T b) : evalMatrix T a = evalMatrix T b := by
  ext i j p
  obtain ⟨w, hn, hr, hi⟩ := i.property
  have ei : i = (⟨(encode T w).1, ⟨w, hn, hr, rfl⟩⟩ : Live T) :=
    Subtype.ext hi.symm
  subst i
  let x : retainedSubring T := ⟨word163 w, retainedWord_mem T hr⟩
  have he := congrArg (fun z => liveRow T (x * z)) h
  rw [liveRow_mul_eval, liveRow_mul_eval] at he
  change liveRow T ⟨word163 w, _⟩ ᵥ* evalMatrix T a =
    liveRow T ⟨word163 w, _⟩ ᵥ* evalMatrix T b at he
  rw [liveRow_word_vecMul T ⟨hn, hr⟩, liveRow_word_vecMul T ⟨hn, hr⟩] at he
  have hp := congrArg (fun v => (v j).coeff (FreeMonoid.ofList (encode T w).2 * p)) he
  simpa only [MonoidAlgebra.coeff_single_mul_mul, one_mul] using hp

noncomputable def liveRho : retainedSubring T →+* Matrix (Live T) (Live T) (PathAlgebra T) :=
  (evalRetained T).liftOfSurjective (evalRetained_surjective T) ⟨(evalMatrix T).toRingHom, by
    intro x hx
    rw [RingHom.mem_ker] at hx ⊢
    change evalMatrix T x = 0
    rw [← map_zero (evalMatrix T)]
    apply evalMatrix_eq_of_eval_eq T
    simpa using hx⟩

lemma liveRho_eval (z : FreeAlgebra (ZMod 2) (Input T)) :
    liveRho T (evalRetained T z) = evalMatrix T z :=
  RingHom.liftOfSurjective_comp_apply _ (evalRetained_surjective T) _ _

open _root_.Matrix in
lemma liveRho_row (x : retainedSubring T) : liveRho T x (liveStart T) = liveRow T x := by
  obtain ⟨z, rfl⟩ := evalRetained_surjective T x
  rw [liveRho_eval]
  have h := liveRow_mul_eval T 1 z
  rw [one_mul] at h
  have he := liveRow_word_vecMul T (w := []) ⟨List.IsChain.nil, by simp⟩ (evalMatrix T z)
  change liveRow T 1 ᵥ* evalMatrix T z = _ at he
  rw [h, he]
  funext j
  change _ = MonoidAlgebra.single (1 : FreeMonoid (Edges (TowerLabel T))) 1 *
    evalMatrix T z (liveStart T) j
  rw [← MonoidAlgebra.one_def, one_mul]

noncomputable def liveCut :
    (Live T → PathAlgebra T) →+ (Live T → PathAlgebra T) where
  toFun v i := trailCut T i.val.1 (v i)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

lemma trailCut_eq_self {q : Vertex (TowerLabel T)} {v : PathAlgebra T}
    (h : ∀ w ∈ v.coeff.support, Trail T .start w.toList q) :
    trailCut T q v = v := by
  classical
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single v]
  conv_rhs => rw [← MonoidAlgebra.sum_coeff_single v]
  simp only [Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun w hw => by rw [trailCut_single, ite_eq_left (h w hw)]

lemma liveCut_fix (x : retainedSubring T) : liveCut T (liveRow T x) = liveRow T x := by
  funext i
  apply trailCut_eq_self T
  intro w hw
  exact (encoded_support T x.property hw).2

noncomputable def liveEncode : retainedSubring T →+ (Live T → PathAlgebra T) where
  toFun := liveRow T
  map_zero' := liveRow_zero T
  map_add' := liveRow_add T

lemma liveCut_single_range (i : Live T) (w : FreeMonoid (Edges (TowerLabel T))) (c : ZMod 2) :
    ∃ x : retainedSubring T, liveCut T (Pi.single i (MonoidAlgebra.single w c)) = liveRow T x := by
  classical
  by_cases ht : Trail T .start w.toList i.val.1
  · have hc : Coherent T i.val := by
      obtain ⟨a, hn, hr, ha⟩ := i.property
      rw [← ha]
      exact coherent_encode T ⟨hn, hr⟩
    have hd := trail_decode T hc ht
    have hret := retainedWord_mem T hd.2
    by_cases hz : c = 0
    · subst c
      exact ⟨0, by simp⟩
    · have hc1 : c = 1 := by revert hz; decide +revert
      subst c
      refine ⟨⟨word163 (decode T i.val w.toList), hret⟩, ?_⟩
      funext j
      change trailCut T j.val.1 ((Pi.single i (MonoidAlgebra.single w 1) : Live T → PathAlgebra T) j) =
        encodedRow T (Phi163 (word163 (decode T i.val w.toList))) j.val
      rw [Phi_word_of_normal hd.1, encodedRow_basis, encode_of_trail T hc ht]
      by_cases e : j = i
      · subst j
        rw [Pi.single_eq_same, trailCut_single, ite_eq_left ht, pathRow_at,
          FreeMonoid.ofList_toList]
      · have ev : j.val ≠ i.val := fun h => e (Subtype.ext h)
        simp [pathRow, e, ev]
  · refine ⟨0, ?_⟩
    funext j
    change trailCut T j.val.1 ((Pi.single i (MonoidAlgebra.single w c) : Live T → PathAlgebra T) j) = _
    rw [liveRow_zero]
    by_cases h : j = i
    · subst j
      rw [Pi.single_eq_same, trailCut_single, ite_eq_right ht]
      rfl
    · simp [h]

lemma liveCut_sum_range {I : Type*} (s : Finset I) (f : I → Live T → PathAlgebra T)
    (h : ∀ i ∈ s, ∃ x : retainedSubring T, liveCut T (f i) = liveRow T x) :
    ∃ x : retainedSubring T, liveCut T (∑ i ∈ s, f i) = liveRow T x := by
  classical
  have hc (i : s) : ∃ x : retainedSubring T, liveCut T (f i) = liveEncode T x := h i i.property
  choose x hx using hc
  refine ⟨∑ i : s, x i, ?_⟩
  change liveCut T (∑ i ∈ s, f i) = liveEncode T _
  simp only [map_sum]
  rw [Finset.sum_subtype s (p := (· ∈ s)) (by simp)]
  exact Finset.sum_congr rfl fun i _ => hx i

lemma liveCut_range (v : Live T → PathAlgebra T) :
    ∃ x : retainedSubring T, liveCut T v = liveRow T x := by
  classical
  have hs (i : Live T) (a : PathAlgebra T) :
      ∃ x : retainedSubring T, liveCut T (Pi.single i a) = liveRow T x := by
    rw [← MonoidAlgebra.sum_coeff_single a, Finsupp.sum]
    obtain ⟨x, hx⟩ := liveCut_sum_range (T := T)
      a.coeff.support (fun w => Pi.single i (MonoidAlgebra.single w (a.coeff w)))
      (fun w _ => liveCut_single_range T i w (a.coeff w))
    refine ⟨x, ?_⟩
    rw [← hx]
    congr 1
    funext j
    by_cases he : j = i
    · subst j
      simp [Finset.sum_apply]
    · simp [Finset.sum_apply, he]
  obtain ⟨x, hx⟩ := liveCut_sum_range (T := T) Finset.univ (fun i => Pi.single i (v i))
    (fun i _ => hs i (v i))
  exact ⟨x, by simpa only [Finset.univ_sum_single] using hx⟩

open _root_.Matrix in
lemma liveCut_comm_eval (v : Live T → PathAlgebra T) (z : FreeAlgebra (ZMod 2) (Input T)) :
    liveCut T (v ᵥ* evalMatrix T z) = (liveCut T v) ᵥ* evalMatrix T z := by
  induction z using FreeAlgebra.induction generalizing v with
  | grade0 c =>
    fin_cases c
    · change liveCut T (v ᵥ* evalMatrix T (algebraMap _ _ 0)) = _
      change _ = liveCut T v ᵥ* evalMatrix T (algebraMap _ _ 0)
      simp
    · change liveCut T (v ᵥ* evalMatrix T (algebraMap _ _ 1)) = _
      change _ = liveCut T v ᵥ* evalMatrix T (algebraMap _ _ 1)
      simp
  | grade1 a =>
    rw [show evalMatrix T (FreeAlgebra.ι (ZMod 2) a) = liveMatrix T a by simp [evalMatrix]]
    exact trailCut_vecMul T (fun i : Live T => i.val.1) v _ fun i j w hw =>
      (literal_support T i.property a.property hw).2
  | add a b ha hb => simp only [map_add, vecMul_add, ha, hb]
  | mul a b ha hb => simp only [map_mul, ← vecMul_vecMul, hb, ha]

open _root_.Matrix in
/-- The retained alphabet admits a finite representation that reflects
principal-left-ideal membership through its distinguished row. -/
theorem buffered_row_model : Nonempty (RowModel (retainedSubring T)) := by
  classical
  let e := Fintype.equivFin (Live T)
  let rho := (Matrix.reindexRingEquiv (PathAlgebra T) e).toRingHom.comp (liveRho T)
  let p : (Fin (Fintype.card (Live T)) → PathAlgebra T) →+
      (Fin (Fintype.card (Live T)) → PathAlgebra T) :=
    { toFun := fun v j => liveCut T (v ∘ e) (e.symm j)
      map_zero' := by funext j; exact congrFun (map_zero (liveCut T)) _
      map_add' := by intro a b; funext j; exact congrFun (map_add (liveCut T) _ _) _ }
  have hrow (x : retainedSubring T) (j : Fin (Fintype.card (Live T))) :
      rho x (e (liveStart T)) j = liveRow T x (e.symm j) := by
    change liveRho T x (e.symm (e (liveStart T))) (e.symm j) = _
    rw [e.symm_apply_apply, liveRho_row]
  have hvec (v : Fin (Fintype.card (Live T)) → PathAlgebra T) (x : retainedSubring T) :
      (v ᵥ* rho x) ∘ e = (v ∘ e) ᵥ* liveRho T x := by
    funext i
    simp only [Function.comp_apply, Matrix.vecMul, dotProduct]
    change (∑ j, v j * liveRho T x (e.symm j) (e.symm (e i))) = ∑ j, v (e j) * liveRho T x j i
    rw [e.symm_apply_apply]
    simpa only [e.apply_symm_apply] using
      e.symm.sum_comp (fun j => v (e j) * liveRho T x j i)
  refine ⟨RowModel.ofProjection (e (liveStart T)) rho p ?_ ?_ ?_ ?_⟩
  · intro a b h
    apply liveRow_injective T
    funext j
    simpa only [hrow, e.symm_apply_apply] using congrFun h (e j)
  · intro x
    have h : (rho x (e (liveStart T))) ∘ e = liveRow T x := by
      funext j
      simp only [Function.comp_apply, hrow, e.symm_apply_apply]
    funext j
    change liveCut T ((rho x (e (liveStart T))) ∘ e) (e.symm j) = _
    rw [h, liveCut_fix, hrow]
  · intro v
    obtain ⟨x, hx⟩ := liveCut_range T (v ∘ e)
    refine ⟨x, ?_⟩
    funext j
    change liveCut T (v ∘ e) (e.symm j) = _
    rw [hx, hrow]
  · intro v x
    have h : liveCut T ((v ∘ e) ᵥ* liveRho T x) =
        liveCut T (v ∘ e) ᵥ* liveRho T x := by
      obtain ⟨z, rfl⟩ := evalRetained_surjective T x
      rw [liveRho_eval]
      exact liveCut_comm_eval T _ _
    have hp : (p v) ∘ e = liveCut T (v ∘ e) := by
      funext j
      change liveCut T (v ∘ e) (e.symm (e j)) = _
      rw [e.symm_apply_apply]
    funext j
    change liveCut T ((v ᵥ* rho x) ∘ e) (e.symm j) = _
    rw [hvec, h, ← hp, ← hvec]
    simp only [Function.comp_apply, e.apply_symm_apply]

end DartLean.R163ACCP
