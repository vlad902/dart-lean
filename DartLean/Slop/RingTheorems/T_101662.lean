module

public import DartLean.Slop.Socle.MaxRingSemiArtinian
public import DartLean.Slop.RingTheorems.T_563
public import DartLean.Slop.RingProperties.P_47.Meta
public import DartLean.Slop.PI.PIMatrixRegev

@[expose] public section

/-! # Left and right semi-Artinianity coincide for PI rings

A right module with zero socle would give an orthogonal path of nonzero vectors. After
passing to a faithful quotient, a minimal left ideal of the semiprimitive top supplies
the next corner. T-nilpotence supplies a vector in that corner killed by its radical.
The path then contradicts a multilinear polynomial identity by isolating the ordered term.

The ingredients include Nicholson's exchange lifting (1977) and Markov's symmetry of
T-nilpotence for PI ideals (1985). No published source for the exact implication is known.
-/

/-! ## Orthogonal paths in a socle-free module over a semi-Artinian PI ring -/

namespace DartLean.PISemiArtinian

open MulOpposite

universe u

variable {S : Type u} [Ring S] {X : Type u} [AddCommGroup X] [Module S X]

/-- Every nonzero vector in a socle-free module generates a cyclic module that is not simple. -/
def Bad (X : Type u) [AddCommGroup X] [Module S X] : Prop :=
  ∀ x : X, x ≠ 0 → ∃ t : S, t • x ≠ 0 ∧ ∀ r : S, r • (t • x) ≠ x

private theorem fixed_killed {B : Type u} [Ring B] {Y : Type u} [AddCommGroup Y] [Module B Y]
    (hT : P_97.right B) {f : B} (hf : IsIdempotentElem f)
    (hy : ∃ y : Y, f • y ≠ 0) :
    ∃ y : Y, y ≠ 0 ∧ f • y = y ∧
      ∀ a ∈ Ring.jacobson B, (f * a * f) • y = 0 := by
  classical
  by_contra! h
  obtain ⟨y, hy⟩ := hy
  let P (v : Y) : Prop := v ≠ 0 ∧ f • v = v
  have step (v : { v // P v }) : ∃ a : B, a ∈ Ring.jacobson B ∧ P (a • v.val) := by
    obtain ⟨a, ha, hne⟩ := h _ v.property.1 v.property.2
    refine ⟨f * a * f, Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ ha), hne, ?_⟩
    rw [← mul_smul, ← mul_assoc f (f * a) f, ← mul_assoc f f a, hf.eq]
  choose c hcJ hcP using step
  let v : ℕ → { v // P v } := fun n =>
    Nat.rec ⟨f • y, hy, by rw [← mul_smul, hf.eq]⟩
      (fun _ z => ⟨c z • z.val, hcP z⟩) n
  let g (n : ℕ) := c (v n)
  have heq (n : ℕ) : (v n).val = (PITNil.lChain g 1 n) • (f • y) := by
    induction n with
    | zero => simp [v]
    | succ n ih =>
      change g n • (v n).val = (PITNil.lChain g 1 (n + 1)) • (f • y)
      rw [ih, PITNil.lChain_succ, mul_smul]
  obtain ⟨n, hn⟩ := hT (fun i => op (g i)) (fun i =>
    TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr (hcJ (v i)))
  have hz : PITNil.lChain g 1 (n + 1) = 0 := by
    apply op_injective
    rw [PITNil.op_lChain, op_one, PITNil.rChain_one_eq_prod]
    exact hn
  exact (v (n + 1)).property.1 (by rw [heq (n + 1), hz, zero_smul])

private theorem exists_minimal_top_idempotent {B : Type u} [Ring B] [Nontrivial B]
    (hSA : P_177.right B) (hsp : P_11 B) :
    ∃ f : B, IsIdempotentElem f ∧ f ≠ 0 ∧
      IsAtom (Ideal.span {op f} : Ideal (Bᵐᵒᵖ)) := by
  obtain ⟨L, -, hL, hmin⟩ := hSA ⊥ bot_ne_top
  have hA : IsAtom L := ⟨hL, fun K hK => (hmin _ bot_le hK.le).resolve_right hK.ne⟩
  have hsp := P_11.symmetric hsp
  obtain ⟨f, hf, hf0, rfl⟩ := exists_isIdempotentElem_of_isAtom hsp hA
  exact ⟨f.unop, show f.unop * f.unop = f.unop by simpa using congrArg unop hf.eq, by simpa using hf0, hA⟩

/-- If a radical-corner-annihilated vector is moved nontrivially by a corner element,
that vector can be recovered using an inverse in the primitive corner of the top. -/
private theorem recover {B : Type u} [Ring B] {Y : Type u} [AddCommGroup Y] [Module B Y]
    {f : B} (hf : IsIdempotentElem f)
    (hA : IsAtom (Ideal.span {op (Ideal.Quotient.mk (Ring.jacobson B) f)} :
      Ideal (B ⧸ Ring.jacobson B)ᵐᵒᵖ))
    {x : Y} (hfx : f • x = x) (hJ : ∀ a ∈ Ring.jacobson B, (f * a * f) • x = 0)
    (a : B) (ha : (f * a * f) • x ≠ 0) : ∃ b : B, b • ((f * a * f) • x) = x := by
  let δ : B →+* (B ⧸ Ring.jacobson B) := Ideal.Quotient.mk _
  have hn : δ f * δ a * δ f ≠ 0 := by
    intro hz
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hz
    apply ha
    have hh : f * (f * a * f) * f = f * a * f := by
      calc f * (f * a * f) * f = (f * f) * a * (f * f) := by noncomm_ring
        _ = _ := by rw [hf.eq]
    simpa only [hh] using hJ (f * a * f) hz
  have hn' : op (δ f) * op (δ a) * op (δ f) ≠ 0 := by
    intro hz
    exact hn (by simpa only [unop_mul, unop_op, unop_zero, mul_assoc] using congrArg unop hz)
  have he : IsIdempotentElem (op (δ f)) := by
    have hh := hf.map δ
    exact show op (δ f) * op (δ f) = op (δ f) from
      (op_mul _ _).symm.trans (congrArg op hh.eq)
  obtain ⟨b, -, hb⟩ := exists_corner_inverse he hA hn'
  obtain ⟨b, hb'⟩ : ∃ b' : B, δ b' = b.unop := Ideal.Quotient.mk_surjective _
  have hh : (f * b * f) * (f * a * f) - f ∈ Ring.jacobson B := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change δ ((f * b * f) * (f * a * f) - f) = 0
    simp only [map_sub, map_mul, hb', sub_eq_zero]
    simpa only [unop_mul, unop_op, mul_assoc] using congrArg unop hb
  have hcompressed : f * ((f * b * f) * (f * a * f) - f) * f =
      (f * b * f) * (f * a * f) - f := by
    simp only [mul_sub, sub_mul, hf.eq]
    congr 1
    calc f * ((f * b * f) * (f * a * f)) * f
        = (f * f) * b * f * (f * a * (f * f)) := by noncomm_ring
      _ = _ := by rw [hf.eq]
  refine ⟨f * b * f, ?_⟩
  have := hJ _ hh
  rwa [hcompressed, sub_smul, mul_smul, hfx, sub_eq_zero] at this

private theorem next (hPI : P_51 S) (hSA : P_177.right S)
    (hbad : Bad (S := S) X) (Y : Submodule S X) (hY : Y ≠ ⊥)
    {p : S} (hp : IsIdempotentElem p) (hpY : ∀ y ∈ Y, p • y = y) :
    ∃ e : S, IsIdempotentElem e ∧ p * e = e ∧ e * p = e ∧
      ∃ x ∈ Y, x ≠ 0 ∧ e • x = x ∧
        ∃ t : S, t • x ≠ 0 ∧ ∀ s : S, e • (s • (t • x)) = 0 := by
  classical
  let I := Module.annihilator S Y
  let B := S ⧸ I
  let π : S →+* B := Ideal.Quotient.mk I
  let : Module B Y := Module.quotientAnnihilator
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hsmul (s : S) (y : Y) : π s • y = s • y := rfl
  have hker (s : S) : π s = 0 ↔ ∀ y : Y, s • y = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem (I := I)).trans Module.mem_annihilator
  have hnt : Nontrivial B := by
    apply Ideal.Quotient.nontrivial_iff.mpr
    intro ht
    exact hY (Submodule.annihilator_eq_top_iff.mp ht)
  let := hnt
  have hB := MaxRingSA.P_177_right_of_surjective π hπ hSA
  let D := B ⧸ Ring.jacobson B
  let δ : B →+* D := Ideal.Quotient.mk _
  have hδ : Function.Surjective δ := Ideal.Quotient.mk_surjective
  let : Nontrivial D := Ideal.Quotient.nontrivial_iff.mpr (fun h =>
    one_ne_zero (DartLean.eq_zero_of_isIdempotentElem_of_mem_jacobson (IsIdempotentElem.one :
      IsIdempotentElem (1 : B)) (h ▸ Submodule.mem_top)))
  obtain ⟨g, hg, hg0, hA⟩ := exists_minimal_top_idempotent
    (MaxRingSA.P_177_right_of_surjective δ hδ hB) MarkovMaxPI.P_11_quotient_jacobson
  have hex : IsExchange S := T_563 hSA
  obtain ⟨f, hf, hfg⟩ := (hex.surjective π hπ).exists_isIdempotentElem_map_eq δ hδ hg
  have hpπ : π p = 1 := by
    rw [← sub_eq_zero, ← map_one π, ← map_sub, hker]
    intro y
    rw [sub_smul, one_smul, show p • y = y from Subtype.ext (hpY _ y.property), sub_self]
  let πp : hp.Corner →+* B :=
    { toFun := fun a => π a.val
      map_zero' := map_zero π
      map_one' := hpπ
      map_add' := fun a b => map_add π a.val b.val
      map_mul' := fun a b => map_mul π a.val b.val }
  have hπp : Function.Surjective πp := by
    intro b
    obtain ⟨s, rfl⟩ := hπ b
    refine ⟨Corner.proj hp s, ?_⟩
    change π (p * s * p) = π s
    simp [map_mul, hpπ]
  obtain ⟨e, he, hef⟩ := IsExchange.exists_isIdempotentElem_map_eq (MP_7_P_47 hp hex) πp hπp hf
  have heS : IsIdempotentElem e.val := congrArg Subtype.val he.eq
  change π e.val = f at hef
  have hPIB := P_51_of_surjective π hπ hPI
  obtain ⟨x, hx, hfx, hJ⟩ := fixed_killed
    ((P_97_right_iff_left_of_P_51 hPIB).mpr (T_555 hB)) hf (by
      by_contra! h
      obtain ⟨s, rfl⟩ := hπ f
      have hz := (hker s).mpr (fun y => by simpa only [hsmul] using h y)
      exact hg0 (by rw [← hfg, hz, map_zero]))
  have hx0 : x.val ≠ 0 := fun h => hx (Subtype.ext h)
  obtain ⟨t, ht, htbad⟩ := hbad x.val hx0
  refine ⟨e.val, heS, Corner.mul_val hp e, Corner.val_mul hp e, x.val, x.property, hx0,
    congrArg Subtype.val (show e.val • x = x by rw [← hsmul, hef, hfx]), t, ht, ?_⟩
  intro s
  by_contra hne
  have ha : (f * (π s * π t) * f) • x ≠ 0 := by
    rw [mul_smul, hfx, ← map_mul, ← hef, ← map_mul, hsmul, mul_smul, mul_smul]
    exact fun h => hne (congrArg Subtype.val h)
  obtain ⟨b, hb⟩ := recover hf ((show δ f = g from hfg) ▸ hA) hfx hJ (π s * π t) ha
  obtain ⟨r, rfl⟩ := hπ b
  rw [mul_smul, hfx, ← map_mul, ← hef, ← map_mul, hsmul, hsmul, mul_smul, mul_smul,
    ← mul_smul, ← mul_smul] at hb
  exact htbad _ (congrArg Subtype.val hb)

private structure Frame (S : Type u) [Ring S] (X : Type u) [AddCommGroup X] [Module S X] where
  Y : Submodule S X
  nonzero : Y ≠ ⊥
  p : S
  idem : IsIdempotentElem p
  fixed : ∀ x ∈ Y, p • x = x

private structure Move (F : Frame S X) where
  e : S
  idem : IsIdempotentElem e
  left : F.p * e = e
  right : e * F.p = e
  x : X
  mem : x ∈ F.Y
  nonzero : x ≠ 0
  fixed : e • x = x
  t : S
  next_nonzero : t • x ≠ 0
  next_zero : ∀ s : S, e • (s • (t • x)) = 0

private def Move.advance {F : Frame S X} (m : Move F) : Frame S X where
  Y := Submodule.span S {m.t • m.x}
  nonzero := Submodule.span_singleton_eq_bot.not.mpr m.next_nonzero
  p := F.p - m.e
  idem := show (F.p - m.e) * (F.p - m.e) = F.p - m.e by
    rw [sub_mul, mul_sub, mul_sub, F.idem.eq, m.left, m.right, m.idem.eq, sub_self, sub_zero]
  fixed := by
    intro x hx
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [sub_smul, m.next_zero, sub_zero]
    exact F.fixed _ (F.Y.smul_mem s (F.Y.smul_mem m.t m.mem))

/-- A nonzero module with no simple cyclic submodule gives a path whose edges act like
successive shifts on the distinguished vectors. -/
theorem exists_shift (hPI : P_51 S) (hSA : P_177.right S)
    (hbad : Bad (S := S) X) [Nontrivial X] :
    ∃ (x : ℕ → X) (a : ℕ → S), (∀ n, x n ≠ 0) ∧
      ∀ i j, a i • x j = if i = j then x (j + 1) else 0 := by
  classical
  have moves (F : Frame S X) : Nonempty (Move F) := by
    obtain ⟨e, he, hpe, hep, x, hxY, hx, hxe, t, ht, hzero⟩ :=
      next hPI hSA hbad F.Y F.nonzero F.idem F.fixed
    exact ⟨⟨e, he, hpe, hep, x, hxY, hx, hxe, t, ht, hzero⟩⟩
  let m (F : Frame S X) : Move F := Classical.choice (moves F)
  let F : ℕ → Frame S X := fun n =>
    Nat.rec ⟨⊤, top_ne_bot, 1, IsIdempotentElem.one, fun _ _ => one_smul _ _⟩
      (fun _ F => (m F).advance) n
  let e (n : ℕ) := (m (F n)).e
  let x (n : ℕ) := (m (F n)).x
  let p (n : ℕ) := (F n).p
  have hps (n : ℕ) : p (n + 1) = p n - e n := rfl
  have he (n : ℕ) : IsIdempotentElem (e n) := (m (F n)).idem
  have hp (n : ℕ) : IsIdempotentElem (p n) := (F n).idem
  have hpe (n : ℕ) : p n * e n = e n := (m (F n)).left
  have hep (n : ℕ) : e n * p n = e n := (m (F n)).right
  have hpp {i j : ℕ} (hij : i ≤ j) : p i * p j = p j ∧ p j * p i = p j := by
    induction j, hij using Nat.le_induction with
    | base => exact ⟨(hp i).eq, (hp i).eq⟩
    | succ j hij ih =>
      have hl : p i * e j = e j := by rw [← hpe j, ← mul_assoc, ih.1]
      have hr : e j * p i = e j := by rw [← hep j, mul_assoc, ih.2]
      simp only [hps, mul_sub, sub_mul, ih.1, ih.2, hl, hr, and_self]
  have orth {i j : ℕ} (hij : i < j) : e i * e j = 0 ∧ e j * e i = 0 := by
    have hl : e i * p (i + 1) = 0 := by rw [hps, mul_sub, hep, (he i).eq, sub_self]
    have hr : p (i + 1) * e i = 0 := by rw [hps, sub_mul, hpe, (he i).eq, sub_self]
    have h1 : p (i + 1) * e j = e j := by
      rw [← hpe j, ← mul_assoc, (hpp hij).1]
    have h2 : e j * p (i + 1) = e j := by
      rw [← hep j, mul_assoc, (hpp hij).2]
    constructor
    · calc e i * e j = e i * (p (i + 1) * e j) := by rw [h1]
        _ = 0 := by rw [← mul_assoc, hl, zero_mul]
    · calc e j * e i = (e j * p (i + 1)) * e i := by rw [h2]
        _ = 0 := by rw [mul_assoc, hr, mul_zero]
  have orth' {i j : ℕ} (hij : i ≠ j) : e i * e j = 0 :=
    (lt_or_gt_of_ne hij).elim (fun h => (orth h).1) (fun h => (orth h).2)
  choose c hc using fun n => Submodule.mem_span_singleton.mp
    (show x (n + 1) ∈ Submodule.span S {(m (F n)).t • x n} from (m (F (n + 1))).mem)
  have hefix (n : ℕ) : e n • x n = x n := (m (F n)).fixed
  refine ⟨x, fun n => e (n + 1) * (c n * (m (F n)).t) * e n,
    fun n => (m (F n)).nonzero, fun i j => ?_⟩
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl, mul_smul, hefix, mul_smul, mul_smul, hc i]
    exact hefix (i + 1)
  · have hz : e i • x j = 0 := by
      calc e i • x j = e i • (e j • x j) := by rw [hefix]
        _ = 0 := by rw [← mul_smul, orth' h, zero_smul]
    rw [ite_eq_right h, mul_smul, hz, smul_zero]

end DartLean.PISemiArtinian

namespace DartLean

open MulOpposite

universe u

variable {S : Type u} [Ring S]

private theorem no_shift_of_pi (hPI : P_51 S) {X : Type u} [AddCommGroup X] [Module S X]
    (x : ℕ → X) (a : ℕ → S) (hx : ∀ n, x n ≠ 0)
    (hshift : ∀ i j, a i • x j = if i = j then x (j + 1) else 0) : False := by
  classical
  obtain ⟨n, c, hc, hid⟩ := P51.Regev.exists_perm_identity (P_51.symmetric hPI)
  let eval (l : List ℕ) : S := (l.reverse.map a).prod
  have heval_cons (i : ℕ) (l : List ℕ) : eval (i :: l) = eval l * a i := by
    simp [eval]
  have evaluate (l : List ℕ) (k : ℕ) : eval l • x k =
      if l = List.range' k l.length then x (k + l.length) else 0 := by
    induction l generalizing k with
    | nil => simp [eval]
    | cons i l ih =>
      rw [heval_cons, mul_smul, hshift]
      by_cases h : i = k
      · subst i
        rw [ite_eq_left rfl, ih, List.length_cons, List.range'_succ]
        simp only [List.cons.injEq, true_and]
        rw [show k + 1 + l.length = k + (l.length + 1) by omega]
      · rw [ite_eq_right h, smul_zero, ite_eq_right]
        intro hl
        have := congrArg List.head? hl
        exact h (by simpa [List.range'_succ] using this)
  have heval (σ : Equiv.Perm (Fin n)) :
      ((List.ofFn fun i => op (a (σ i).val)).prod).unop • x 0 =
        if σ = 1 then x n else 0 := by
    let l := List.ofFn fun i => (σ i).val
    have hl : l = List.range n ↔ σ = 1 := by
      have hrange : List.ofFn (fun i : Fin n => i.val) = List.range n := by
        apply List.ext_getElem (by simp)
        intro j hj hj'
        simp
      rw [← hrange, List.ofFn_inj]
      constructor
      · intro h
        ext i
        exact congrFun h i
      · rintro rfl
        rfl
    rw [MulOpposite.unop_list_prod]
    simpa [l, eval, List.map_reverse, List.map_ofFn, Function.comp_def, ← List.range_eq_range'] using
      (show eval l • x 0 = if σ = 1 then x n else 0 by
        simpa [hl, l, ← List.range_eq_range'] using evaluate l 0)
  have hz := congrArg (fun y : Sᵐᵒᵖ => y.unop • x 0) (hid fun i => op (a i.val))
  change (MulOpposite.opAddEquiv.symm (∑ σ, c σ • _)) • x 0 = (0 : S) • x 0 at hz
  simp only [map_sum, map_zsmul, Finset.sum_smul, smul_assoc, zero_smul] at hz
  change (∑ σ, c σ • ((List.ofFn fun i => op (a (σ i).val)).prod).unop • x 0) = 0 at hz
  simp only [heval, smul_ite, smul_zero] at hz
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))] at hz
  · exact hx n (by simpa [hc] using hz)
  · intro σ _ hσ
    simp [hσ]
  · simp

private theorem left_of_right (hPI : P_51 S) (hSA : P_177.right S) : P_177.left S := by
  classical
  intro N hN
  let X := S ⧸ N
  let : Nontrivial X := Ideal.Quotient.nontrivial_iff.mpr hN
  by_contra hcover
  have hbad : PISemiArtinian.Bad (S := S) X := by
    intro x hx
    by_contra! h
    let A : Submodule S X := Submodule.span S {x}
    have hA : IsAtom A := by
      refine ⟨Submodule.span_singleton_eq_bot.not.mpr hx, fun B hBA => ?_⟩
      by_contra hB
      obtain ⟨y, hyB, hy⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hB
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp (hBA.le hyB)
      obtain ⟨r, hr⟩ := h t hy
      exact hBA.ne (le_antisymm hBA.le ((Submodule.span_singleton_le_iff_mem _ _).mpr
        (hr ▸ B.smul_mem r hyB)))
    let f := N.comapMkQRelIso
    have hf0 : f ⊥ = ⟨N, Set.mem_Ici.mpr le_rfl⟩ := by
      apply Subtype.ext
      exact Submodule.ker_mkQ N
    apply hcover
    refine ⟨(f A).val, (f A).property, fun h => hA.ne_bot (f.injective ((Subtype.ext h).trans hf0.symm)),
      fun M hNM hMA => ?_⟩
    let M' : Set.Ici N := ⟨M, hNM⟩
    have hle : f.symm M' ≤ A := f.symm_apply_le.mpr hMA
    rcases hA.le_iff.mp hle with he | he
    · left
      exact congrArg Subtype.val (by rw [← f.apply_symm_apply M', he, hf0] :
        M' = (⟨N, Set.mem_Ici.mpr le_rfl⟩ : Set.Ici N))
    · right
      exact congrArg Subtype.val (by rw [← f.apply_symm_apply M', he] : M' = f A)
  obtain ⟨x, a, hx, hshift⟩ := PISemiArtinian.exists_shift hPI hSA hbad
  exact no_shift_of_pi hPI x a hx hshift

/-- Under a polynomial identity, semi-Artinianity is left–right symmetric. -/
@[dart_ring_theorem]
theorem T_101662 :
    P_51 S ∧ P_177.left S ↔ P_51 S ∧ P_177.right S := by
  constructor
  · rintro ⟨hPI, hSA⟩
    exact ⟨hPI, left_of_right (S := Sᵐᵒᵖ) (P_51.symmetric hPI)
      (P_177.well_defined (RingEquiv.opOp S) hSA)⟩
  · rintro ⟨hPI, hSA⟩
    exact ⟨hPI, left_of_right hPI hSA⟩

end DartLean
