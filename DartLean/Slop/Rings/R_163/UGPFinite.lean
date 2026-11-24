module

public import DartLean.Slop.Rings.R_163.ACCPNormal
public import DartLean.Slop.Rings.R_163.UGPPaths
public import Mathlib.Algebra.MonoidAlgebra.Module
public import DartLean.Slop.Rings.R_163.P_88
public import DartLean.Slop.Rings.R_163.Subsets
public import DartLean.Slop.RingProperties.P_157.Def

@[expose] public section

/-! Labels for the normal-word junction graph. -/

namespace DartLean.R163UGP

open R163ACCP

/-- A junction entering a left base vertex can accept any of its literals.
A junction leaving a right base vertex can accept any of its literals. -/
inductive CoarseVertex where
  | left
  | right
  | tower (a : Let163)

noncomputable instance : DecidableEq CoarseVertex := Classical.decEq _

def coarseVertex : Let163 → CoarseVertex
  | .g (.a _) | .g (.b _) => .left
  | .g (.c _) | .g (.d _) => .right
  | a => .tower a

/-- Initial labels retain the literal unless it is a left base letter. -/
noncomputable def initialLabel (a : Let163) : Option Let163 :=
  if coarseVertex a = .left then none else some a

/-- Final labels retain the literal unless it is a right base letter. -/
noncomputable def finalLabel (a : Let163) : Option Let163 :=
  if coarseVertex a = .right then none else some a

def initialVertex : Option Let163 → CoarseVertex
  | none => .left
  | some a => coarseVertex a

def finalVertex : Option Let163 → CoarseVertex
  | none => .right
  | some a => coarseVertex a

@[simp] lemma initialVertex_initialLabel (a : Let163) :
    initialVertex (initialLabel a) = coarseVertex a := by
  simp only [initialLabel]
  split <;> simp_all [initialVertex]

@[simp] lemma finalVertex_finalLabel (a : Let163) :
    finalVertex (finalLabel a) = coarseVertex a := by
  simp only [finalLabel]
  split <;> simp_all [finalVertex]

lemma allowed_replace_initial {a b : Let163} (h : initialLabel a = initialLabel b)
    (c : Let163) : Allowed c a ↔ Allowed c b := by
  cases a with
  | g a =>
    cases b with
    | g b =>
      cases a <;> cases b <;>
        simp_all [initialLabel, coarseVertex] <;> cases c <;>
        simp [Allowed, kill163, leading]
    | x n S => cases a <;> simp [initialLabel, coarseVertex] at h
    | y n S => cases a <;> simp [initialLabel, coarseVertex] at h
  | x n S =>
    have hb : initialLabel b = some (.x n S) := by simpa [initialLabel, coarseVertex] using h.symm
    unfold initialLabel at hb
    split at hb <;> simp_all
  | y n S =>
    have hb : initialLabel b = some (.y n S) := by simpa [initialLabel, coarseVertex] using h.symm
    unfold initialLabel at hb
    split at hb <;> simp_all

lemma allowed_replace_final {a b : Let163} (h : finalLabel a = finalLabel b)
    (c : Let163) : Allowed a c ↔ Allowed b c := by
  cases a with
  | g a =>
    cases b with
    | g b =>
      cases a <;> cases b <;> simp_all [finalLabel, coarseVertex] <;>
        cases c <;> simp [Allowed, kill163, leading]
    | x n S => cases a <;> simp [finalLabel, coarseVertex] at h
    | y n S => cases a <;> simp [finalLabel, coarseVertex] at h
  | x n S =>
    have hb : finalLabel b = some (.x n S) := by simpa [finalLabel, coarseVertex] using h.symm
    unfold finalLabel at hb
    split at hb <;> simp_all
  | y n S =>
    have hb : finalLabel b = some (.y n S) := by simpa [finalLabel, coarseVertex] using h.symm
    unfold finalLabel at hb
    split at hb <;> simp_all

lemma allowed_replace_labels {a a' b b' : Let163}
    (ha : finalLabel a = finalLabel a') (hb : initialLabel b = initialLabel b') :
    Allowed a b ↔ Allowed a' b' :=
  (allowed_replace_final ha b).trans (allowed_replace_initial hb a')

/-- The labels on either side of a single vertex determine its literal. -/
lemma labels_injective : Function.Injective (fun a => (initialLabel a, finalLabel a)) := by
  intro a b h
  have hi : initialLabel a = initialLabel b := congrArg Prod.fst h
  have hf : finalLabel a = finalLabel b := congrArg Prod.snd h
  by_cases hc : coarseVertex a = .left
  · have hd : coarseVertex b = .left := by
      rw [← initialVertex_initialLabel b, ← hi, initialVertex_initialLabel, hc]
    simpa [finalLabel, hc, hd] using hf
  · have hd : coarseVertex b ≠ .left := by
      rw [← initialVertex_initialLabel b, ← hi, initialVertex_initialLabel]
      exact hc
    simpa [initialLabel, hc, hd] using hi

/-- At a common coarse vertex, every attained initial label can be paired
with every attained final label. The resulting literal is one of the
literals representing the two labels. -/
lemma combine_labels (a b : Let163) (hv : coarseVertex a = coarseVertex b) :
    ∃ c, (c = a ∨ c = b) ∧ initialLabel c = initialLabel a ∧ finalLabel c = finalLabel b := by
  cases a with
  | g a =>
    cases b with
    | g b =>
      cases a <;> cases b <;> simp [coarseVertex] at hv <;>
        first
        | (refine ⟨_, .inr rfl, ?_, rfl⟩
           simp [initialLabel, coarseVertex]
           done)
        | (refine ⟨_, .inl rfl, rfl, ?_⟩
           simp [finalLabel, coarseVertex])
    | x n S => cases a <;> simp [coarseVertex] at hv
    | y n S => cases a <;> simp [coarseVertex] at hv
  | x n S =>
    cases b with
    | g b => cases b <;> simp [coarseVertex] at hv
    | x m T =>
      have h : Let163.x n S = .x m T := by simpa [coarseVertex] using hv
      exact ⟨_, .inl rfl, rfl, congrArg finalLabel h⟩
    | y m T => simp [coarseVertex] at hv
  | y n S =>
    cases b with
    | g b => cases b <;> simp [coarseVertex] at hv
    | x m T => simp [coarseVertex] at hv
    | y m T =>
      have h : Let163.y n S = .y m T := by simpa [coarseVertex] using hv
      exact ⟨_, .inl rfl, rfl, congrArg finalLabel h⟩

/-- The attained labels and vertices of a finite alphabet. Taking images
makes each label carry evidence that it has a representative. -/
noncomputable def initialLabels (S : Finset Let163) : Finset (Option Let163) := by
  classical
  exact S.image initialLabel

noncomputable def finalLabels (S : Finset Let163) : Finset (Option Let163) := by
  classical
  exact S.image finalLabel

noncomputable def coarseVertices (S : Finset Let163) : Finset CoarseVertex :=
  S.image coarseVertex

abbrev Literal (S : Finset Let163) := {a // a ∈ S}
abbrev Initial (S : Finset Let163) := {i // i ∈ initialLabels S}
abbrev Final (S : Finset Let163) := {j // j ∈ finalLabels S}
abbrev Vertex (S : Finset Let163) := {v // v ∈ coarseVertices S}

variable {S : Finset Let163}

noncomputable def initial (a : Literal S) : Initial S :=
  ⟨initialLabel a, by
    classical
    exact Finset.mem_image_of_mem initialLabel a.property⟩

noncomputable def final (a : Literal S) : Final S :=
  ⟨finalLabel a, by
    classical
    exact Finset.mem_image_of_mem finalLabel a.property⟩

def coarse (a : Literal S) : Vertex S :=
  ⟨coarseVertex a, Finset.mem_image_of_mem coarseVertex a.property⟩

lemma initial_surjective : Function.Surjective (@initial S) := by
  classical
  intro i
  obtain ⟨a, ha, hv⟩ := Finset.mem_image.mp i.property
  exact ⟨⟨a, ha⟩, Subtype.ext hv⟩

lemma final_surjective : Function.Surjective (@final S) := by
  classical
  intro j
  obtain ⟨a, ha, hv⟩ := Finset.mem_image.mp j.property
  exact ⟨⟨a, ha⟩, Subtype.ext hv⟩

noncomputable def initialCoarse (i : Initial S) : Vertex S :=
  ⟨initialVertex i, by
    obtain ⟨a, rfl⟩ := initial_surjective i
    rw [show initialVertex (initial a) = coarseVertex a from initialVertex_initialLabel a]
    exact (coarse a).property⟩

noncomputable def finalCoarse (j : Final S) : Vertex S :=
  ⟨finalVertex j, by
    obtain ⟨a, rfl⟩ := final_surjective j
    rw [show finalVertex (final a) = coarseVertex a from finalVertex_finalLabel a]
    exact (coarse a).property⟩

@[simp] lemma initialCoarse_initial (a : Literal S) : initialCoarse (initial a) = coarse a :=
  Subtype.ext (initialVertex_initialLabel a)

@[simp] lemma finalCoarse_final (a : Literal S) : finalCoarse (final a) = coarse a :=
  Subtype.ext (finalVertex_finalLabel a)

lemma existsUnique_literal (i : Initial S) (j : Final S) (hv : initialCoarse i = finalCoarse j) :
    ∃! a : Literal S, initial a = i ∧ final a = j := by
  obtain ⟨a, rfl⟩ := initial_surjective i
  obtain ⟨b, rfl⟩ := final_surjective j
  rw [initialCoarse_initial, finalCoarse_final] at hv
  obtain ⟨c, hc, hi, hj⟩ := combine_labels a b (congrArg Subtype.val hv)
  have hmem : c ∈ S := by rcases hc with rfl | rfl <;> exact Subtype.property _
  refine ⟨⟨c, hmem⟩, ⟨Subtype.ext hi, Subtype.ext hj⟩, ?_⟩
  intro d ⟨hd₁, hd₂⟩
  apply Subtype.ext
  apply labels_injective
  exact Prod.ext ((congrArg Subtype.val hd₁).trans hi.symm)
    ((congrArg Subtype.val hd₂).trans hj.symm)

/-- A normal junction is specified by the final label of its left literal
and the initial label of its right literal. In particular an LH junction
retains both literals. -/
def IsJunction (p : Final S × Initial S) : Prop :=
  ∃ a b : Literal S, final a = p.1 ∧ initial b = p.2 ∧ Allowed a b

abbrev Junction (S : Finset Let163) := {p : Final S × Initial S // IsJunction p}

noncomputable def source (e : Junction S) : Vertex S := finalCoarse e.val.1

noncomputable def target (e : Junction S) : Vertex S := initialCoarse e.val.2

noncomputable def junction (a b : Literal S) (h : Allowed a b) : Junction S :=
  ⟨(final a, initial b), ⟨a, b, rfl, rfl, h⟩⟩

lemma allowed_of_junction (e : Junction S) {a b : Literal S}
    (ha : final a = e.val.1) (hb : initial b = e.val.2) : Allowed a b := by
  obtain ⟨c, d, hc, hd, h⟩ := e.property
  exact (allowed_replace_labels (congrArg Subtype.val (ha.trans hc.symm))
    (congrArg Subtype.val (hb.trans hd.symm))).mpr h

/-- Read a nonempty word through its first label, internal junctions,
and last label. -/
def Describes : Initial S → List (Junction S) → Final S → List (Literal S) → Prop
  | i, [], j, [a] => initial a = i ∧ final a = j
  | i, e :: es, j, a :: as =>
      initial a = i ∧ final a = e.val.1 ∧ Describes e.val.2 es j as
  | _, _, _, _ => False

lemma Describes.head_label {i : Initial S} {es : List (Junction S)} {j : Final S}
    {a : Literal S} {as : List (Literal S)} (h : Describes i es j (a :: as)) :
    initial a = i := by
  cases es with
  | nil =>
    cases as with
    | nil => exact h.1
    | cons _ _ => exact h.elim
  | cons e es => exact h.1

lemma Describes.nonempty_word {i : Initial S} {es : List (Junction S)} {j : Final S}
    {l : List (Literal S)} (h : Describes i es j l) : l ≠ [] := by
  rintro rfl
  cases es <;> exact h

lemma Describes.connects {i : Initial S} {es : List (Junction S)} {j : Final S}
    {l : List (Literal S)} (h : Describes i es j l) :
    Connects source target (initialCoarse i) es (finalCoarse j) := by
  induction es generalizing i l with
  | nil =>
    obtain ⟨a, as, rfl⟩ := List.ne_nil_iff_exists_cons.mp h.nonempty_word
    cases as with
    | nil =>
      obtain ⟨rfl, rfl⟩ := h
      change initialCoarse (initial a) = finalCoarse (final a)
      simp
    | cons b bs => exact h.elim
  | cons e es ih =>
    obtain ⟨a, as, rfl⟩ := List.ne_nil_iff_exists_cons.mp h.nonempty_word
    obtain ⟨rfl, ha, hs⟩ := h
    refine ⟨?_, ih hs⟩
    change initialCoarse (initial a) = finalCoarse e.val.1
    rw [← ha, finalCoarse_final, initialCoarse_initial]

lemma Describes.normal {i : Initial S} {es : List (Junction S)} {j : Final S}
    {l : List (Literal S)} (h : Describes i es j l) :
    Normal (l.map Subtype.val) := by
  induction es generalizing i l with
  | nil =>
    obtain ⟨a, as, rfl⟩ := List.ne_nil_iff_exists_cons.mp h.nonempty_word
    cases as with
    | nil => simp
    | cons b bs => exact h.elim
  | cons e es ih =>
    obtain ⟨a, as, rfl⟩ := List.ne_nil_iff_exists_cons.mp h.nonempty_word
    obtain ⟨_, ha, hs⟩ := h
    obtain ⟨b, bs, rfl⟩ := List.ne_nil_iff_exists_cons.mp hs.nonempty_word
    exact List.isChain_cons_cons.mpr ⟨allowed_of_junction e ha hs.head_label, ih hs⟩

lemma existsUnique_word_of_path (i : Initial S) (es : List (Junction S)) (j : Final S)
    (h : Connects source target (initialCoarse i) es (finalCoarse j)) :
    ∃! l : List (Literal S), Describes i es j l := by
  induction es generalizing i with
  | nil =>
    obtain ⟨a, ha, huniq⟩ := existsUnique_literal i j h
    refine ⟨[a], ha, ?_⟩
    intro l hl
    obtain ⟨b, bs, rfl⟩ := List.ne_nil_iff_exists_cons.mp hl.nonempty_word
    cases bs with
    | nil => exact congrArg (fun c => [c]) (huniq b hl)
    | cons c cs => exact hl.elim
  | cons e es ih =>
    obtain ⟨hc, h⟩ := connects_cons.mp h
    obtain ⟨a, ha, hau⟩ := existsUnique_literal i e.val.1 hc
    obtain ⟨as, has, hasu⟩ := ih e.val.2 h
    refine ⟨a :: as, ⟨ha.1, ha.2, has⟩, ?_⟩
    intro l hl
    obtain ⟨b, bs, rfl⟩ := List.ne_nil_iff_exists_cons.mp hl.nonempty_word
    obtain ⟨hb, hb', hbs⟩ := hl
    rw [hau b ⟨hb, hb'⟩, hasu bs hbs]

lemma existsUnique_path_of_word (l : List (Literal S))
    (hl : l ≠ []) (hn : Normal (l.map Subtype.val)) :
    ∃! p : Initial S × List (Junction S) × Final S, Describes p.1 p.2.1 p.2.2 l := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons a l ih =>
    cases l with
    | nil =>
      refine ⟨(initial a, [], final a), ⟨rfl, rfl⟩, ?_⟩
      rintro ⟨i, es, j⟩ hp
      cases es with
      | nil =>
        obtain ⟨rfl, rfl⟩ := hp
        rfl
      | cons e es =>
        exact (hp.2.2).nonempty_word rfl |>.elim
    | cons b bs =>
      obtain ⟨hab, htail⟩ := List.isChain_cons_cons.mp hn
      obtain ⟨⟨i, es, j⟩, h, huniq⟩ := ih (List.cons_ne_nil _ _) htail
      have hi : initial b = i := h.head_label
      subst i
      let e := junction a b hab
      refine ⟨(initial a, e :: es, j), ⟨rfl, rfl, h⟩, ?_⟩
      rintro ⟨i, fs, k⟩ hp
      cases fs with
      | nil => exact hp.elim
      | cons f fs =>
        obtain ⟨rfl, hf, hrs⟩ := hp
        have hfi : initial b = f.val.2 := hrs.head_label
        have hfe : f = e := Subtype.ext (Prod.ext hf.symm hfi.symm)
        subst f
        have he := huniq (initial b, fs, k) hrs
        have ht : (fs, k) = (es, j) := congrArg Prod.snd he
        cases ht
        rfl

/-- Join the readings of two normal words through a compatible junction. -/
lemma Describes.append_junction {i : Initial S} {j : Final S} {e : Junction S}
    {es fs : List (Junction S)} {l m : List (Literal S)}
    (hl : Describes i es e.val.1 l) (hm : Describes e.val.2 fs j m) :
    Describes i (es ++ e :: fs) j (l ++ m) := by
  induction es generalizing i l with
  | nil =>
    obtain ⟨a, as, rfl⟩ := List.ne_nil_iff_exists_cons.mp hl.nonempty_word
    cases as with
    | nil => exact ⟨hl.1, hl.2, hm⟩
    | cons _ _ => exact hl.elim
  | cons f es ih =>
    obtain ⟨a, as, rfl⟩ := List.ne_nil_iff_exists_cons.mp hl.nonempty_word
    exact ⟨hl.1, hl.2.1, ih hl.2.2⟩

lemma Describes.final_label {i : Initial S} {es : List (Junction S)} {j : Final S}
    {l : List (Literal S)} {a : Literal S} (h : Describes i es j (l ++ [a])) :
    final a = j := by
  induction l generalizing i es with
  | nil =>
    cases es with
    | nil => exact h.2
    | cons e es => exact (h.2.2.nonempty_word rfl).elim
  | cons b l ih =>
    cases es with
    | nil =>
      cases l <;> exact h.elim
    | cons e es => exact ih h.2.2

lemma Describes.change_last {i : Initial S} {es : List (Junction S)}
    {l : List (Literal S)} {a b : Literal S} {j : Final S}
    (h : Describes i es j (l ++ [a])) (he : initial b = initial a) :
    Describes i es (final b) (l ++ [b]) := by
  induction l generalizing i es with
  | nil =>
    cases es with
    | nil => exact ⟨he.trans h.1, rfl⟩
    | cons e es => exact (h.2.2.nonempty_word rfl).elim
  | cons c l ih =>
    cases es with
    | nil => cases l <;> exact h.elim
    | cons e es => exact ⟨h.1, h.2.1, ih h.2.2⟩

lemma Describes.change_first {i : Initial S} {es : List (Junction S)} {j : Final S}
    {l : List (Literal S)} {a b : Literal S} (h : Describes i es j (a :: l))
    (he : final b = final a) : Describes (initial b) es j (b :: l) := by
  cases es with
  | nil =>
    cases l with
    | nil => exact ⟨rfl, he.trans h.2⟩
    | cons c l => exact h.elim
  | cons e es => exact ⟨rfl, he.trans h.2.1, h.2.2⟩

end DartLean.R163UGP

end

@[expose] public section

/-! The normal-word basis and its encoding as path matrices. -/

namespace DartLean.R163UGP

open R163ACCP

variable {S : Finset Let163}

/-- Positive normal words over a fixed alphabet, as a subset of the words
indexing the regular representation of the ring. -/
def PositiveNormal (S : Finset Let163) (l : List Let163) : Prop :=
  l ≠ [] ∧ Normal l ∧ ∀ a ∈ l, a ∈ S

abbrev NormalWord (S : Finset Let163) := {l : List Let163 // PositiveNormal S l}

abbrev PathData (S : Finset Let163) :=
  {p : (Initial S × Final S) × FreeMonoid (Junction S) //
    Connects source target (initialCoarse p.1.1) p.2.toList (finalCoarse p.1.2)}

noncomputable def attached (w : NormalWord S) : List (Literal S) :=
  w.val.attachWith (· ∈ S) w.property.2.2

@[simp] lemma attached_map (w : NormalWord S) : (attached w).map Subtype.val = w.val :=
  List.attachWith_map_subtype_val _

lemma attached_ne_nil (w : NormalWord S) : attached w ≠ [] := by
  intro h
  exact w.property.1 (by simpa [h] using (attached_map w).symm)

lemma attached_normal (w : NormalWord S) : Normal ((attached w).map Subtype.val) := by
  rw [attached_map]
  exact w.property.2.1

lemma existsUnique_pathData (w : NormalWord S) :
    ∃! p : PathData S, Describes p.val.1.1 p.val.2.toList p.val.1.2 (attached w) := by
  obtain ⟨⟨i, es, j⟩, h, huniq⟩ :=
    existsUnique_path_of_word _ (attached_ne_nil w) (attached_normal w)
  refine ⟨⟨((i, j), FreeMonoid.ofList es), ?_⟩, ?_, ?_⟩
  · simpa only [FreeMonoid.toList_ofList] using h.connects
  · simpa only [FreeMonoid.toList_ofList] using h
  · intro p hp
    have he := huniq (p.val.1.1, p.val.2.toList, p.val.1.2) hp
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun q => (q.1, q.2.2)) he
    · exact congrArg FreeMonoid.ofList (congrArg (fun q => q.2.1) he)

noncomputable def pathOf (w : NormalWord S) : PathData S :=
  (existsUnique_pathData w).exists.choose

lemma pathOf_describes (w : NormalWord S) :
    Describes (pathOf w).val.1.1 (pathOf w).val.2.toList (pathOf w).val.1.2 (attached w) :=
  (existsUnique_pathData w).exists.choose_spec

lemma pathOf_injective : Function.Injective (@pathOf S) := by
  intro u w h
  obtain ⟨l, _, huniq⟩ :=
    existsUnique_word_of_path _ _ _ (pathOf u).property
  have hu := huniq _ (pathOf_describes u)
  have hw := huniq _ (h ▸ pathOf_describes w)
  apply Subtype.ext
  rw [← attached_map u, ← attached_map w, hu, hw]

lemma pathOf_surjective : Function.Surjective (@pathOf S) := by
  intro p
  obtain ⟨l, hl, _⟩ := existsUnique_word_of_path _ _ _ p.property
  let w : NormalWord S := ⟨l.map Subtype.val, fun h =>
    hl.nonempty_word (List.map_eq_nil_iff.mp h), hl.normal, fun a ha => by
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
      exact b.property⟩
  have hatt : attached w = l := List.map_injective_iff.mpr Subtype.val_injective (attached_map w)
  obtain ⟨q, _, huniq⟩ := existsUnique_pathData w
  exact ⟨w, (huniq _ (pathOf_describes w)).trans (huniq p (hatt.symm ▸ hl)).symm⟩

noncomputable def normalWordEquivPath : NormalWord S ≃ PathData S :=
  Equiv.ofBijective pathOf ⟨pathOf_injective, pathOf_surjective⟩

abbrev JunctionMatrix (S : Finset Let163) :=
  Matrix (Initial S) (Final S) (WordAlgebra (Junction S))

abbrev Triple (S : Finset Let163) :=
  (Initial S × Final S) × FreeMonoid (Junction S)

def IsPath (p : Triple S) : Prop :=
  Connects source target (initialCoarse p.1.1) p.2.toList (finalCoarse p.1.2)

noncomputable def matrixCoeffsFun :
    JunctionMatrix S ≃ₗ[ZMod 2] ((Initial S × Final S) →
      FreeMonoid (Junction S) →₀ ZMod 2) where
  toFun A p := (A p.1 p.2).coeff
  invFun x := Matrix.of (fun i j => MonoidAlgebra.ofCoeff (x (i, j)))
  left_inv A := by ext; rfl
  right_inv x := by funext p; cases p; rfl
  map_add' A B := rfl
  map_smul' c A := rfl

/-- Flatten the coefficients of the finitely many entries. -/
noncomputable def matrixCoeffs :
    JunctionMatrix S ≃ₗ[ZMod 2] (Triple S →₀ ZMod 2) :=
  matrixCoeffsFun ≪≫ₗ (Finsupp.linearEquivFunOnFinite (ZMod 2) (FreeMonoid (Junction S) →₀ ZMod 2) (Initial S × Final S)).symm ≪≫ₗ
    (Finsupp.curryLinearEquiv (ZMod 2)).symm

@[simp] lemma matrixCoeffs_apply (A : JunctionMatrix S) (p : Triple S) :
    matrixCoeffs A p = (A p.1.1 p.1.2).coeff p.2 := by
  simp [matrixCoeffs, Finsupp.uncurry_apply, matrixCoeffsFun, Finsupp.linearEquivFunOnFinite]
  rfl

lemma pathMatrix_iff_coeffs (A : JunctionMatrix S) :
    PathMatrix source target initialCoarse finalCoarse A ↔
      matrixCoeffs A ∈ Finsupp.supported (ZMod 2) (ZMod 2) {p | IsPath p} := by
  rw [Finsupp.mem_supported]
  constructor
  · intro h p hp
    have hp' := Finsupp.mem_support_iff.mp hp
    rw [matrixCoeffs_apply] at hp'
    exact h p.1.1 p.1.2 p.2 (Finsupp.mem_support_iff.mpr hp')
  · intro h i j w hw
    have hw' : ((i, j), w) ∈ (matrixCoeffs A).support := by
      rw [Finsupp.mem_support_iff, matrixCoeffs_apply]
      exact Finsupp.mem_support_iff.mp hw
    exact h hw'

/-- Linear correspondence between positive normal-form vectors and vectors
on the path data. -/
noncomputable def pathCoeffs :
    wordsSat163 (PositiveNormal S) ≃ₗ[ZMod 2]
      Finsupp.supported (ZMod 2) (ZMod 2) {p : Triple S | IsPath p} :=
  Finsupp.supportedEquivFinsupp _ ≪≫ₗ
    Finsupp.domLCongr (R := ZMod 2) normalWordEquivPath ≪≫ₗ
    (Finsupp.supportedEquivFinsupp (R := ZMod 2) {p : Triple S | IsPath p}).symm

/-- Encode a positive normal-form vector as a junction matrix. -/
noncomputable def encodeVector : wordsSat163 (PositiveNormal S) →ₗ[ZMod 2] JunctionMatrix S :=
  matrixCoeffs.symm.toLinearMap.comp ((Submodule.subtype _).comp pathCoeffs.toLinearMap)

lemma encodeVector_injective : Function.Injective (@encodeVector S) :=
  matrixCoeffs.symm.injective.comp (Subtype.val_injective.comp pathCoeffs.injective)

lemma encodeVector_paths (x : wordsSat163 (PositiveNormal S)) :
    PathMatrix source target initialCoarse finalCoarse (encodeVector x) := by
  apply (pathMatrix_iff_coeffs _).mpr
  change matrixCoeffs (matrixCoeffs.symm (pathCoeffs x).val) ∈ _
  rw [LinearEquiv.apply_symm_apply]
  exact (pathCoeffs x).property

lemma encodeVector_onto (A : JunctionMatrix S)
    (h : PathMatrix source target initialCoarse finalCoarse A) :
    ∃ x, @encodeVector S x = A := by
  let p : Finsupp.supported (ZMod 2) (ZMod 2) {p : Triple S | IsPath p} :=
    ⟨matrixCoeffs A, (pathMatrix_iff_coeffs A).mp h⟩
  refine ⟨pathCoeffs.symm p, ?_⟩
  change matrixCoeffs.symm (pathCoeffs (pathCoeffs.symm p)).val = A
  rw [LinearEquiv.apply_symm_apply]
  exact matrixCoeffs.symm_apply_apply A

/-- The basis vector at a positive normal word. -/
noncomputable def wordBasis (w : NormalWord S) : wordsSat163 (PositiveNormal S) :=
  ⟨e163 w.val, e163_mem_wordsSat163 w.property⟩

lemma pathCoeffs_wordBasis (w : NormalWord S) :
    (pathCoeffs (wordBasis w)).val = Finsupp.single (pathOf w).val 1 := by
  classical
  have hw : Finsupp.supportedEquivFinsupp (R := ZMod 2) {q : List Let163 | PositiveNormal S q}
      (wordBasis w) = Finsupp.single w 1 := by
    apply (Finsupp.supportedEquivFinsupp (R := ZMod 2) {q : List Let163 | PositiveNormal S q}).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    apply Subtype.ext
    exact (Finsupp.supportedEquivFinsupp_symm_single
      (R := ZMod 2) {q : List Let163 | PositiveNormal S q} w (1 : ZMod 2)).symm
  change ((Finsupp.supportedEquivFinsupp (R := ZMod 2) {p : Triple S | IsPath p}).symm
    (Finsupp.domLCongr (R := ZMod 2) normalWordEquivPath
      (Finsupp.supportedEquivFinsupp (R := ZMod 2) {q : List Let163 | PositiveNormal S q} (wordBasis w)))).val = _
  rw [hw, Finsupp.domLCongr_single]
  exact Finsupp.supportedEquivFinsupp_symm_single _ _ _

open Classical in
lemma encodeVector_wordBasis (w : NormalWord S) :
    encodeVector (wordBasis w) =
      Matrix.single (pathOf w).val.1.1 (pathOf w).val.1.2
        (MonoidAlgebra.single (pathOf w).val.2 1) := by
  classical
  apply matrixCoeffs.injective
  change matrixCoeffs (matrixCoeffs.symm (pathCoeffs (wordBasis w)).val) = _
  rw [LinearEquiv.apply_symm_apply, pathCoeffs_wordBasis]
  ext p
  rw [matrixCoeffs_apply]
  obtain ⟨⟨i, j⟩, m⟩ := p
  by_cases hi : i = (pathOf w).val.1.1 <;> by_cases hj : j = (pathOf w).val.1.2 <;>
    simp [Matrix.single, Finsupp.single_apply, Prod.ext_iff, MonoidAlgebra.coeff_single,
      eq_comm, hi, hj]

end DartLean.R163UGP

end

@[expose] public section

/-! Reduce R₁₆₃'s UGP to products of positive elements. -/

namespace DartLean.R163UGP

open R163ACCP

lemma eps_sec (v : V163) : eps163 (sec163 v) = v [] := by
  classical
  induction v using Finsupp.induction with
  | zero => simp
  | single_add w c v _ _ ih =>
    rw [map_add, map_add, ih, Finsupp.add_apply, add_left_inj]
    rw [← Finsupp.smul_single_one, map_smul, map_smul]
    change c • eps163 (sec163 (e163 w)) = (c • Finsupp.single w 1) []
    rw [Finsupp.smul_apply]
    rw [sec163_e163]
    cases w with
    | nil => simp [word163_nil]
    | cons hd tl =>
      have hh : eps163 (rep163 hd) = 0 := by cases hd <;> exact eps163_v163 _
      simp [word163_cons, hh]

lemma eps_Phi (r : R_163) : eps163 r = Phi163 r [] := by
  rw [← eps_sec, sec163_Phi163]

/-- A common principal left ideal with a regular generator has associated
generators. Both multipliers have augmentation one. -/
lemma associated_of_regular {a b r s : R_163} (hb : eps163 b ≠ 0)
    (hr : a = r * b) (hs : b = s * a) :
    ∃ u : R_163, IsUnit u ∧ a = u * b := by
  have hbreg : b ∈ nonZeroDivisors R_163 := by
    by_contra h
    exact hb ((R_163_mem_zeroDivisors_iff b).mp h)
  have hsr : s * r = 1 := by
    have hb0 : (s * r - 1) * b = 0 := by
      rw [sub_mul, one_mul, mul_assoc, ← hr, ← hs, sub_self]
    exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hbreg).2 _ hb0)
  have hr1 : eps163 r ≠ 0 := by
    intro hz
    have h := congrArg eps163 hsr
    simp [hz] at h
  have hrreg : r ∈ nonZeroDivisors R_163 := by
    by_contra h
    exact hr1 ((R_163_mem_zeroDivisors_iff r).mp h)
  have hrs : r * s = 1 := by
    have hr0 : (r * s - 1) * r = 0 := by
      rw [sub_mul, one_mul, mul_assoc, hsr, mul_one, sub_self]
    exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hrreg).2 _ hr0)
  exact ⟨r, ⟨⟨r, s, hrs, hsr⟩, rfl⟩, hr⟩

/-- In the remaining branch, generators and the corrections to both
multipliers lie in the augmentation ideal. -/
theorem left_ugp_of_positive
    (positive : ∀ a b z t : R_163, eps163 a = 0 → eps163 b = 0 →
      eps163 z = 0 → eps163 t = 0 → a = (1 + z) * b → b = (1 + t) * a →
      ∃ u : R_163, IsUnit u ∧ a = u * b) : P_157.left R_163 := by
  intro a b hab
  obtain ⟨r, hr⟩ := Set.ext_iff.mp hab a |>.mp ⟨1, by simp⟩
  obtain ⟨s, hs⟩ := Set.ext_iff.mp hab b |>.mpr ⟨1, by simp⟩
  by_cases hb₀ : b = 0
  · have ha : a = 0 := by rw [hr, hb₀, mul_zero]
    exact ⟨1, isUnit_one, by rw [ha, hb₀, mul_zero]⟩
  by_cases hb : eps163 b = 0
  · have ha : eps163 a = 0 := by rw [hr, map_mul, hb, mul_zero]
    have ha₀ : a ≠ 0 := fun h => hb₀ (by rw [hs, h, mul_zero])
    have hm : minLength a ha₀ = minLength b hb₀ :=
      le_antisymm (minLength_le_of_eq_mul hb₀ ha₀ hs) (minLength_le_of_eq_mul ha₀ hb₀ hr)
    have hr₁ : eps163 r = 1 := (eps_Phi r).trans (one_constant_of_eq_mul ha₀ hb₀ hr hm)
    have hs₁ : eps163 s = 1 := (eps_Phi s).trans (one_constant_of_eq_mul hb₀ ha₀ hs hm.symm)
    refine positive a b (r - 1) (s - 1) ha hb ?_ ?_ ?_ ?_
    · rw [map_sub, hr₁, map_one, sub_self]
    · rw [map_sub, hs₁, map_one, sub_self]
    · rwa [add_comm (1 : R_163) (r - 1), sub_add_cancel]
    · rwa [add_comm (1 : R_163) (s - 1), sub_add_cancel]
  · exact associated_of_regular hb hr hs

theorem right_ugp_of_left (h : P_157.left R_163) : P_157.right R_163 :=
  RingProperty.right_of_starRing starRing163 h

end DartLean.R163UGP

end

@[expose] public section

/-! Finite alphabets closed under the normal-form rewrites. -/

namespace DartLean.R163UGP

open R163ACCP

/-- A finite alphabet may keep arbitrary tower letters and must contain all
base letters below an index bound that dominates its base letters. -/
structure ClosedAlphabet (S : Finset Let163) where
  bound : ℕ
  a_mem : ∀ {i}, i ≤ bound → LA163 i ∈ S
  b_mem : ∀ {i}, i ≤ bound → LB163 i ∈ S
  c_mem : ∀ {i}, i ≤ bound → LC163 i ∈ S
  d_mem : ∀ {i}, i ≤ bound → LD163 i ∈ S
  a_bound : ∀ {i}, LA163 i ∈ S → i ≤ bound
  b_bound : ∀ {i}, LB163 i ∈ S → i ≤ bound
  c_bound : ∀ {i}, LC163 i ∈ S → i ≤ bound
  d_bound : ∀ {i}, LD163 i ∈ S → i ≤ bound

def baseIndex : Let163 → ℕ
  | .g (.a i) | .g (.b i) | .g (.c i) | .g (.d i) => i
  | _ => 0

open Classical in
noncomputable def boundedAlphabet (S : Finset Let163) : Finset Let163 :=
  let R := Finset.range (S.sup baseIndex + 1)
  S ∪ (R.image LA163 ∪ R.image LB163 ∪ R.image LC163 ∪ R.image LD163)

lemma le_boundedAlphabet (S : Finset Let163) : S ⊆ boundedAlphabet S := by
  classical
  intro a ha
  exact Finset.mem_union_left _ ha

noncomputable def boundedAlphabet_closed (S : Finset Let163) :
    ClosedAlphabet (boundedAlphabet S) := by
  classical
  let n := S.sup baseIndex
  have hl (i : ℕ) (hi : i ≤ n) : i ∈ Finset.range (n + 1) := by simp [hi]
  have ha : ∀ a ∈ boundedAlphabet S, baseIndex a ≤ n := by
    intro a hm
    rcases Finset.mem_union.mp hm with hm | hm
    · exact Finset.le_sup (f := baseIndex) hm
    · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range] at hm
      rcases hm with (((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) <;>
        exact Nat.le_of_lt_succ hi
  refine ⟨n, ?_, ?_, ?_, ?_, fun h => ha _ h, fun h => ha _ h,
    fun h => ha _ h, fun h => ha _ h⟩
  · exact fun h => Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem LA163 (hl _ h)))))
  · exact fun h => Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem LB163 (hl _ h)))))
  · exact fun h => Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem LC163 (hl _ h))))
  · exact fun h => Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem LD163 (hl _ h)))

def Over (S : Finset Let163) (l : List Let163) : Prop := ∀ a ∈ l, a ∈ S

lemma over_cons {S : Finset Let163} {a : Let163} {l : List Let163} :
    Over S (a :: l) ↔ a ∈ S ∧ Over S l := by
  simp only [Over, List.mem_cons, forall_eq_or_imp]

lemma over_append {S : Finset Let163} {l m : List Let163} :
    Over S (l ++ m) ↔ Over S l ∧ Over S m := by
  simp [Over, List.mem_append, or_imp, forall_and]

lemma ClosedAlphabet.act_mem {S : Finset Let163} (hS : ClosedAlphabet S)
    {a : Let163} {w : List Let163} (ha : a ∈ S) (hw : Over S w) :
    act163 a w ∈ wordsSat163 (Over S) := by
  cases w with
  | nil => exact e163_mem_wordsSat163 (over_cons.mpr ⟨ha, by simp [Over]⟩)
  | cons b w =>
    by_cases hk : kill163 a b
    · rw [act163_cons_of_kill _ hk]
      exact zero_mem _
    rw [act163_cons_of_not_kill _ hk]
    refine add_mem (e163_mem_wordsSat163 (over_cons.mpr ⟨ha, hw⟩)) ?_
    obtain ⟨hb, htail⟩ := over_cons.mp hw
    unfold corr163
    split
    · rename_i n
      refine Submodule.sum_mem _ fun p hp => e163_mem_wordsSat163 ?_
      have h : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
      have hn := hS.c_bound hb
      exact over_cons.mpr ⟨hS.a_mem (by omega), over_cons.mpr ⟨hS.c_mem (by omega), htail⟩⟩
    · rename_i n
      refine add_mem (Submodule.sum_mem _ fun p hp => e163_mem_wordsSat163 ?_)
        (Submodule.sum_mem _ fun p hp => e163_mem_wordsSat163 ?_)
      · have h : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
        have hn := hS.d_bound hb
        exact over_cons.mpr ⟨hS.a_mem (by omega), over_cons.mpr ⟨hS.d_mem (by omega), htail⟩⟩
      · have h : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
        have hn := hS.d_bound hb
        exact over_cons.mpr ⟨hS.b_mem (by omega), over_cons.mpr ⟨hS.c_mem (by omega), htail⟩⟩
    · rename_i n
      refine Submodule.sum_mem _ fun p hp => e163_mem_wordsSat163 ?_
      have h : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
      have hn := hS.d_bound hb
      exact over_cons.mpr ⟨hS.b_mem (by omega), over_cons.mpr ⟨hS.d_mem (by omega), htail⟩⟩
    · exact zero_mem _

lemma ClosedAlphabet.rho_word_mem {S : Finset Let163} (hS : ClosedAlphabet S)
    {u : List Let163} (hu : Over S u) {v : V163} (hv : v ∈ wordsSat163 (Over S)) :
    rho163 (word163 u) v ∈ wordsSat163 (Over S) := by
  induction u with
  | nil => simpa [word163_nil] using hv
  | cons a u ih =>
    rw [word163_cons, map_mul, mul_apply_eq_comp, rho_rep]
    exact actL163_mem_wordsSat163 (fun _ hw => hS.act_mem (over_cons.mp hu).1 hw)
      (ih (over_cons.mp hu).2)

noncomputable def retainedAlphabetRing {S : Finset Let163} (hS : ClosedAlphabet S) :
    Subring R_163 where
  carrier := {r | Phi163 r ∈ wordsSat163 (Over S)}
  zero_mem' := by simp [Phi163_zero]
  one_mem' := by
    change Phi163 1 ∈ wordsSat163 (Over S)
    rw [Phi_one]
    exact e163_mem_wordsSat163 (by simp [Over])
  add_mem' := by
    intro x y hx hy
    change Phi163 (x + y) ∈ wordsSat163 (Over S)
    rw [Phi_add]
    exact add_mem hx hy
  neg_mem' := by
    intro x hx
    change Phi163 (-x) ∈ wordsSat163 (Over S)
    rw [← zero_sub, Phi_sub, Phi163_zero, zero_sub]
    exact neg_mem hx
  mul_mem' := by
    intro x y hx hy
    change Phi163 (x * y) ∈ wordsSat163 (Over S)
    rw [← product_Phi]
    exact product_mem_words (fun u v w hu hv hw =>
      (Finsupp.mem_supported _ _).mp
        (hS.rho_word_mem hu (e163_mem_wordsSat163 hv)) (Finsupp.mem_support_iff.mpr hw)) hx hy

/-- Every finite family is contained in a common retained alphabet ring. -/
theorem exists_closed_alphabet {ι : Type*} [Finite ι] (r : ι → R_163) :
    ∃ (S : Finset Let163) (hS : ClosedAlphabet S), ∀ i, r i ∈ retainedAlphabetRing hS := by
  classical
  let _ := Fintype.ofFinite ι
  let T : Finset Let163 := Finset.univ.biUnion
    (fun i => (Phi163 (r i)).support.biUnion List.toFinset)
  refine ⟨boundedAlphabet T, boundedAlphabet_closed T, fun i => ?_⟩
  change Phi163 (r i) ∈ wordsSat163 (Over (boundedAlphabet T))
  simp only [wordsSat163, Finsupp.mem_supported]
  intro w hw a ha
  exact le_boundedAlphabet T (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
    Finset.mem_biUnion.mpr ⟨w, hw, List.mem_toFinset.mpr ha⟩⟩)

end DartLean.R163UGP

end
