module

public import DartLean.Slop.Distributive.SemihereditarySerial
public import DartLean.Slop.Dimension.SemihereditaryRightFlat
public import DartLean.Slop.Distributive.SerialAnnihilator
public import DartLean.Slop.Distributive.UniserialNoetherian
public import DartLean.Slop.RingTheorems.T_615
public import DartLean.RingProperties.P_70.Def
public import DartLean.Slop.RingTheorems.T_100190
public import DartLean.Slop.RingTheorems.T_75
public import DartLean.Slop.RingTheorems.T_10
public import DartLean.Slop.RingTheorems.T_11
public import DartLean.Slop.RingTheorems.T_116
public import DartLean.Slop.RingTheorems.T_204

@[expose] public section

universe u

namespace DartLean

/-! # Semiprime left serial right Noetherian rings are right serial and left Noetherian

Tuganbaev, *Semidistributive Modules and Rings* (1998), Theorem 11.75 (2)⟹(1): a semiprime left
serial right Noetherian ring is right serial and left Noetherian.  Tuganbaev's proof reduces to
prime rings and uses the `J`-adic intersection together with a theorem of Chatters on right
Noetherian right hereditary rings.  The route here avoids both:

* **right serial.**  Semiprime + ACC on right annihilators gives left nonsingular (`T_100190`);
  left serial + left nonsingular gives left semihereditary
  (`P_71_left_of_P_73_left_of_P_77_left`, `T_615`); left semihereditary +
  right coherent gives right semihereditary (`P_71_right_of_P_71_left_of_P_87_right`, Chase); and a
  semiperfect semiprime ring of finite right uniform dimension which is right semihereditary is
  right serial (`SemihereditarySerial.P_77_left_of_P_71_left` on `Rᵐᵒᵖ`).
* **left Noetherian** (`fg_of_le`).  Take idempotents `xₗ` with `∑ xₗ = 1` and every `R xₗ`
  uniserial.  Every `xₗ` is local, so `xₗ R` is uniserial too (`rchain`), and the corner
  `Cₗ = xₗ R xₗ` is a two-sided chain ring that is right Noetherian, hence (Puninski, Lemma 7.16,
  `UniserialNoeth.exists_gen_of_or`) every left ideal of `Cₗ` is principal (`corner_principal`).
  Let `K ≤ R xₖ` be a left ideal.  `K = ∑ⱼ R xⱼ K` is a finite sum of a chain, so `K = R xⱼ K`
  for one `j`.  If `xⱼ K ≠ 0`, semiprimeness gives `y = xₖ r xⱼ` with `xⱼ K y ≠ 0`; the left
  ideal `{xⱼ n y : n ∈ K}` of `Cⱼ` is `Cⱼ xⱼ n₁ y`, and since right multiplication by `y` is
  injective on `R xₖ` (left nonsingular + uniform, `T_615Aux.eq_zero_of_mul_eq_zero`),
  `xⱼ K ⊆ Cⱼ xⱼ n₁`, so `K = R xⱼ n₁` is cyclic. -/

/-- A finite supremum of Noetherian submodules is Noetherian. -/
theorem isNoetherian_biSup {R : Type u} [Ring R] {M : Type*} [AddCommGroup M] [Module R M] {ι : Type*}
    (f : ι → Submodule R M) (hf : ∀ i, IsNoetherian R (f i)) (s : Finset ι) :
    IsNoetherian R ↥(⨆ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (⨆ i ∈ (∅ : Finset ι), f i) = ⊥ := by simp
    rw [h0]; infer_instance
  | insert a s _ ih =>
    rw [Finset.iSup_insert]
    exact isNoetherian_sup _ _

namespace SerialSemiprimeNoeth

open MulOpposite ContKasch

variable {R : Type u} [Ring R]

/-- An elementwise chain condition on `R e` gives the chain condition on left ideals below
`R e`. -/
theorem chain_of_elem {e : R} (he : IsIdempotentElem e)
    (h : ∀ a b : R, (∃ r, a * e = r * (b * e)) ∨ (∃ r, b * e = r * (a * e))) :
    ∀ J K : Ideal R, J ≤ Ideal.span {e} → K ≤ Ideal.span {e} → J ≤ K ∨ K ≤ J := by
  have hmem : ∀ z ∈ Ideal.span ({e} : Set R), z * e = z := fun z hz => by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    rw [mul_assoc, he.eq]
  intro J K hJ hK
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨u, huJ, huK⟩, ⟨v, hvK, hvJ⟩⟩ :=
    And.intro (Set.not_subset.mp hcon.1) (Set.not_subset.mp hcon.2)
  rcases h u v with ⟨r, hr⟩ | ⟨r, hr⟩
  · rw [hmem u (hJ huJ), hmem v (hK hvK)] at hr
    exact huK (hr ▸ K.mul_mem_left r hvK)
  · rw [hmem u (hJ huJ), hmem v (hK hvK)] at hr
    exact hvJ (hr ▸ J.mul_mem_left r huJ)

/-- **Left serial decomposition**: finitely many idempotents `xₗ`, `∑ xₗ = 1`, with the left
ideals below each `R xₗ` forming a chain. -/
theorem exists_family (h : P_77.left R) :
    ∃ (κ : Type u) (_ : Fintype κ) (x : κ → R), ∑ l, x l = 1 ∧ (∀ l, IsIdempotentElem (x l)) ∧
      ∀ l, ∀ J K : Ideal R, J ≤ Ideal.span {x l} → K ≤ Ideal.span {x l} → J ≤ K ∨ K ≤ J := by
  obtain ⟨κ, hκ, x, hsum, hid, hch⟩ := SerialAnn.exists_idempotents h
  exact ⟨κ, hκ, x, hsum, hid, fun l => chain_of_elem (hid l) (hch l)⟩

/-- A semiperfect ring of finite left uniform dimension has a finite family of local idempotents
summing to `1`. -/
theorem exists_local_family (h25 : P_25 R) (h85 : P_85.left R) :
    ∃ (n : ℕ) (ε : Fin n → R), ∑ i, ε i = 1 ∧ ∀ i, IsLocalIdempotent (ε i) := by
  have hI0 := isSemipotentRing_of_p25 h25
  have horth := orthogonallyFinite_of_no_infinite_iSupIndep h85
  obtain ⟨l, hprim, -, -, hlsum⟩ := exists_splitsIntoPrimitives_one horth
  refine ⟨l.length, fun i => l[i], ?_, fun i =>
    isLocalIdempotent_of_isPrimitiveIdempotent hI0 (hprim _ (List.getElem_mem _))⟩
  change ∑ i : Fin l.length, l[(i : ℕ)] = 1
  rw [Fin.sum_univ_getElem, hlsum]

/-- **`e R` is uniserial (elementwise)** for a local idempotent `e` of a semiperfect semiprime
right semihereditary ring of finite right uniform dimension. -/
theorem rchain (h25 : P_25 R) (h11 : P_11 R) (h85 : P_85.right R) (h71 : P_71.right R) {e : R}
    (he : IsLocalIdempotent e) {a b : R} (ha : e * a = a) (hb : e * b = b) :
    (∃ r, a = b * r) ∨ ∃ r, b = a * r := by
  have h25' : P_25 Rᵐᵒᵖ := (SymmetricRingProperty.symmetric_iff' R P_25).mp h25
  have h11' : P_11 Rᵐᵒᵖ := (SymmetricRingProperty.symmetric_iff' R P_11).mp h11
  obtain ⟨n, ε, hsum, hloc⟩ := exists_local_family (R := Rᵐᵒᵖ) h25' h85
  rcases SemihereditarySerial.span_le_or_le (R := Rᵐᵒᵖ) h11' h85 h71 hsum hloc
      (KaschCS.isLocalIdempotent_op he) (x := op a) (y := op b) (by rw [← op_mul, ha])
      (by rw [← op_mul, hb]) with h | h
  · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self _))
    exact Or.inl ⟨unop r, by simpa using (congrArg unop hr).symm⟩
  · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self _))
    exact Or.inr ⟨unop r, by simpa using (congrArg unop hr).symm⟩

/-! ### The corner `e R e` -/

theorem p76_of_lc {S : Type u} [Ring S] (h : UniserialNoeth.LC S) : P_76.toPred S := by
  intro I J
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨u, huI, huJ⟩, ⟨v, hvJ, hvI⟩⟩ :=
    And.intro (Set.not_subset.mp hcon.1) (Set.not_subset.mp hcon.2)
  rcases h u v with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact huJ (J.mul_mem_left a hvJ)
  · exact hvI (I.mul_mem_left a huI)

theorem lc_op_of_rc {S : Type u} [Ring S] (h : UniserialNoeth.RC S) : UniserialNoeth.LC Sᵐᵒᵖ := by
  intro x y
  rcases h (unop x) (unop y) with ⟨a, ha⟩ | ⟨a, ha⟩
  · exact Or.inl ⟨op a, by rw [← op_unop x, ha, op_mul, op_unop]⟩
  · exact Or.inr ⟨op a, by rw [← op_unop y, ha, op_mul, op_unop]⟩

theorem lc_corner {e : R} (he : IsIdempotentElem e)
    (hU : ∀ J K : Ideal R, J ≤ Ideal.span {e} → K ≤ Ideal.span {e} → J ≤ K ∨ K ≤ J) :
    UniserialNoeth.LC he.Corner := by
  have hmem : ∀ q : he.Corner, Ideal.span {q.val} ≤ Ideal.span ({e} : Set R) := fun q =>
    (Ideal.span_singleton_le_iff_mem _).mpr
      (Ideal.mem_span_singleton'.mpr ⟨q.val, Corner.val_mul he q⟩)
  have key : ∀ x y : he.Corner, Ideal.span {x.val} ≤ Ideal.span {y.val} → ∃ a, x = a * y := by
    intro x y h
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self _))
    refine ⟨Corner.proj he r, Subtype.ext ?_⟩
    change x.val = e * r * e * y.val
    rw [mul_assoc (e * r), Corner.mul_val he y, mul_assoc, hr, Corner.mul_val he x]
  intro x y
  rcases hU _ _ (hmem x) (hmem y) with h | h
  · exact Or.inl (key x y h)
  · exact Or.inr (key y x h)

theorem rc_corner {e : R} (he : IsIdempotentElem e)
    (h : ∀ a b : R, e * a = a → e * b = b → (∃ r, a = b * r) ∨ ∃ r, b = a * r) :
    UniserialNoeth.RC he.Corner := by
  have key : ∀ x y : he.Corner, ∀ r : R, x.val = y.val * r → ∃ a, x = y * a := by
    intro x y r hr
    refine ⟨Corner.proj he r, Subtype.ext ?_⟩
    change x.val = y.val * (e * r * e)
    rw [← mul_assoc, ← mul_assoc, Corner.val_mul he y, ← hr, Corner.val_mul he x]
  intro x y
  rcases h x.val y.val (Corner.mul_val he x) (Corner.mul_val he y) with ⟨r, hr⟩ | ⟨r, hr⟩
  · exact Or.inl (key x y r hr)
  · exact Or.inr (key y x r hr)

/-- The opposite of a corner is the corner of the opposite. -/
def opCornerEquiv {e : R} (he : IsIdempotentElem e) (he' : IsIdempotentElem (op e)) :
    (he.Corner)ᵐᵒᵖ ≃+* he'.Corner where
  toFun x := ⟨op (unop x).val, (Subsemigroup.mem_corner_iff he').mpr
    ⟨by rw [← op_mul, Corner.val_mul he], by rw [← op_mul, Corner.mul_val he]⟩⟩
  invFun y := op ⟨unop y.val, (Subsemigroup.mem_corner_iff he).mpr
    ⟨by simpa only [unop_mul, unop_op] using congrArg unop (Corner.val_mul he' y),
      by simpa only [unop_mul, unop_op] using congrArg unop (Corner.mul_val he' y)⟩⟩
  left_inv x := rfl
  right_inv y := rfl
  map_mul' x y := Subtype.ext (op_mul (unop y).val (unop x).val)
  map_add' x y := Subtype.ext (op_add (unop x).val (unop y).val)

/-- The corner of a right Noetherian ring is right Noetherian. -/
theorem isNoetherianRing_corner_op [IsNoetherianRing Rᵐᵒᵖ] {e : R} (he : IsIdempotentElem e) :
    IsNoetherianRing (he.Corner)ᵐᵒᵖ := by
  have he' : IsIdempotentElem (op e) := by rw [IsIdempotentElem, ← op_mul, he.eq]
  have := Corner.isNoetherianRing he'
  exact isNoetherianRing_of_ringEquiv _ (opCornerEquiv he he').symm

/-- **Every left ideal of the corner is principal** when `R e` and `e R` are uniserial and `R`
is right Noetherian (Puninski, Lemma 7.16, applied to the two-sided chain ring `e R e`). -/
theorem corner_principal [IsNoetherianRing Rᵐᵒᵖ] {e : R} (he : IsIdempotentElem e) (he0 : e ≠ 0)
    (hU : ∀ J K : Ideal R, J ≤ Ideal.span {e} → K ≤ Ideal.span {e} → J ≤ K ∨ K ≤ J)
    (hr : ∀ a b : R, e * a = a → e * b = b → (∃ r, a = b * r) ∨ ∃ r, b = a * r) :
    ∀ I : Ideal he.Corner, ∃ g, I = Ideal.span {g} := by
  have : Nontrivial he.Corner := ⟨⟨1, 0, fun h => he0 (congrArg Subtype.val h)⟩⟩
  have hl : P_76.left he.Corner := p76_of_lc (lc_corner he hU)
  have hr' : P_76.right he.Corner := p76_of_lc (lc_op_of_rc (rc_corner he hr))
  have hN : P_64.right he.Corner := isNoetherianRing_corner_op he
  obtain ⟨p, hp⟩ := UniserialNoeth.exists_gen_of_or hl hr' (Or.inr hN)
  intro I
  rcases hp.ideal I with h | ⟨k, -, h⟩
  · exact ⟨0, by rw [h, Ideal.span_singleton_eq_bot.mpr rfl]⟩
  · exact ⟨_, h⟩

/-! ### Left Noetherian -/

section Noeth

variable {κ : Type*} [Fintype κ] {x : κ → R}

/-- **Every left ideal inside a uniserial column `R xₖ` is principal**, given semiprime, left
nonsingular, and principal left ideals in every corner `xⱼ R xⱼ`. -/
theorem fg_of_le (h11 : P_11 R) (hns : IsLeftNonsingular R) (hsum : ∑ l, x l = 1)
    (hid : ∀ l, IsIdempotentElem (x l))
    (hU : ∀ l, ∀ J K : Ideal R, J ≤ Ideal.span {x l} → K ≤ Ideal.span {x l} → J ≤ K ∨ K ≤ J)
    (hP : ∀ l, x l ≠ 0 → ∀ I : Ideal (hid l).Corner, ∃ g, I = Ideal.span {g})
    (k : κ) (K : Ideal R) (hK : K ≤ Ideal.span {x k}) : K.FG := by
  classical
  have hKk : ∀ n ∈ K, n * x k = n := fun n hn => by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp (hK hn)
    rw [mul_assoc, (hid k).eq]
  by_cases hK0 : K = ⊥
  · rw [hK0]; exact Submodule.fg_bot
  -- the pieces `R xⱼ K`
  let g : κ → Ideal R := fun j => Ideal.span ((x j * ·) '' (K : Set R))
  have hgK : ∀ j, g j ≤ K := fun j => Ideal.span_le.mpr (by
    rintro _ ⟨n, hn, rfl⟩; exact K.mul_mem_left _ hn)
  have hKg : K ≤ ⨆ j ∈ (Finset.univ : Finset κ), g j := by
    intro n hn
    have : n = ∑ j, x j * n := by rw [← Finset.sum_mul, hsum, one_mul]
    rw [this]
    exact Submodule.sum_mem_biSup fun j _ => Ideal.subset_span ⟨n, hn, rfl⟩
  have hne : (Finset.univ : Finset κ).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hK0
    rw [eq_bot_iff]
    refine hKg.trans ?_
    simp [h]
  obtain ⟨j, -, hj⟩ := T_615Aux.exists_max_of_chain g Finset.univ hne
    (fun a _ b _ => hU k _ _ ((hgK a).trans hK) ((hgK b).trans hK))
  have hKj : K = g j := le_antisymm (hKg.trans (iSup₂_le fun i hi => hj i hi)) (hgK j)
  -- a nonzero element of `xⱼ K`
  obtain ⟨n0, hn0K, hs0⟩ : ∃ n0 ∈ K, x j * n0 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hK0
    rw [hKj, eq_bot_iff, Ideal.span_le]
    rintro _ ⟨n, hn, rfl⟩
    exact (Submodule.mem_bot R).mpr (hcon n hn)
  have hxj0 : x j ≠ 0 := fun h => hs0 (by rw [h, zero_mul])
  obtain ⟨r, hr⟩ : ∃ r, x j * n0 * r * (x j * n0) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hs0 (h11 _ hcon)
  have hs0k : x j * n0 * x k = x j * n0 := by rw [mul_assoc, hKk n0 hn0K]
  have hyne : x k * (r * x j) ≠ 0 := by
    intro h0
    apply hr
    have : x j * n0 * r * (x j * n0) = x j * n0 * x k * (r * x j) * n0 := by
      rw [hs0k]; simp only [mul_assoc]
    rw [this, mul_assoc (x j * n0) (x k), h0, mul_zero, zero_mul]
  obtain ⟨y, hy⟩ : ∃ y, y = x k * (r * x j) := ⟨_, rfl⟩
  have hyj : y * x j = y := by rw [hy, mul_assoc, mul_assoc, (hid j).eq]
  -- the left ideal `{xⱼ n y : n ∈ K}` of the corner
  have hmemC : ∀ n : R, x j * n * y ∈ Subsemigroup.corner (x j) := fun n =>
    (Subsemigroup.mem_corner_iff (hid j)).mpr
      ⟨by rw [← mul_assoc, ← mul_assoc, (hid j).eq], by rw [mul_assoc, hyj]⟩
  let I : Ideal (hid j).Corner :=
    { carrier := {c | ∃ n ∈ K, c.val = x j * n * y}
      add_mem' := by
        rintro a b ⟨n, hn, ha⟩ ⟨m, hm, hb⟩
        refine ⟨n + m, K.add_mem hn hm, ?_⟩
        change a.val + b.val = _
        rw [ha, hb, mul_add, add_mul]
      zero_mem' := ⟨0, K.zero_mem, by
        change (0 : R) = _
        rw [mul_zero, zero_mul]⟩
      smul_mem' := by
        rintro c a ⟨n, hn, ha⟩
        refine ⟨c.val * n, K.mul_mem_left _ hn, ?_⟩
        change c.val * a.val = _
        rw [ha, ← mul_assoc, ← mul_assoc, ← mul_assoc, Corner.val_mul (hid j) c,
          Corner.mul_val (hid j) c] }
  obtain ⟨g1, hg1⟩ := hP j hxj0 I
  obtain ⟨n1, hn1K, hg1v⟩ : g1 ∈ I := hg1 ▸ Ideal.mem_span_singleton_self g1
  have hsub : K ≤ Ideal.span {x j * n1} := by
    rw [hKj, Ideal.span_le]
    rintro _ ⟨n, hn, rfl⟩
    let c : (hid j).Corner := ⟨x j * n * y, hmemC n⟩
    have hcI : c ∈ I := ⟨n, hn, rfl⟩
    rw [hg1] at hcI
    obtain ⟨a, ha⟩ := (Ideal.mem_span_singleton' (α := (hid j).Corner)).mp hcI
    have ha' : a.val * (x j * n1 * y) = x j * n * y := by
      rw [← hg1v]; exact congrArg Subtype.val ha
    set k' := x j * n - a.val * (x j * n1) with hk'
    have hk1 : k' * x k = k' := by
      rw [hk', sub_mul, mul_assoc, hKk n hn, mul_assoc, mul_assoc, hKk n1 hn1K]
    have hk2 : k' * (x k * (r * x j)) = 0 := by
      rw [← hy, hk', sub_mul, ← ha', mul_assoc, mul_assoc, mul_assoc, sub_self]
    have := T_615Aux.eq_zero_of_mul_eq_zero hns (hU k) (Ideal.mem_span_singleton_self (x k))
      (hid k) hyne hk1 hk2
    rw [hk', sub_eq_zero] at this
    change x j * n ∈ Ideal.span {x j * n1}
    rw [this]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have hKeq : K = Ideal.span {x j * n1} :=
    le_antisymm hsub ((Ideal.span_singleton_le_iff_mem _).mpr (K.mul_mem_left _ hn1K))
  rw [hKeq]
  exact Submodule.fg_span_singleton _

/-- Assembly: every column `R xₖ` is Noetherian, so `R` is left Noetherian. -/
theorem isNoetherianRing_of (h11 : P_11 R) (hns : IsLeftNonsingular R) (hsum : ∑ l, x l = 1)
    (hid : ∀ l, IsIdempotentElem (x l))
    (hU : ∀ l, ∀ J K : Ideal R, J ≤ Ideal.span {x l} → K ≤ Ideal.span {x l} → J ≤ K ∨ K ≤ J)
    (hP : ∀ l, x l ≠ 0 → ∀ I : Ideal (hid l).Corner, ∃ g, I = Ideal.span {g}) :
    IsNoetherianRing R := by
  have hf : ∀ k, IsNoetherian R (Ideal.span {x k}) := fun k =>
    isNoetherian_submodule.mpr fun K hK => fg_of_le h11 hns hsum hid hU hP k K hK
  have htop : (⨆ k ∈ (Finset.univ : Finset κ), Ideal.span {x k}) = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← hsum]
    exact Submodule.sum_mem_biSup fun k _ => Ideal.mem_span_singleton_self _
  have hN := isNoetherian_biSup (fun k => Ideal.span {x k}) hf Finset.univ
  rw [htop] at hN
  change IsNoetherian R R
  exact isNoetherian_of_linearEquiv Submodule.topEquiv

end Noeth

/-- **Tuganbaev 11.75 (2)⟹(1)**: a semiprime left serial right Noetherian ring is right serial
and left Noetherian. -/
theorem P_77_right_and_P_64_left (h11 : P_11 R) (h77 : P_77.left R) (h64 : P_64.right R) :
    P_77.right R ∧ P_64.left R := by
  have : IsNoetherianRing Rᵐᵒᵖ := h64
  have h86 : P_86.left Rᵐᵒᵖ := T_10 (R := Rᵐᵒᵖ) h64
  have h85 : P_85.right R := h86.1
  have h89 : P_89.right R := (T_116_mirror.mp h86).1
  have h73 : P_73.left R := (T_100190 ⟨h11, h89⟩).1
  have h71l : P_71.left R := P_71_left_of_P_73_left_of_P_77_left ⟨h73, h77⟩
  have h87 : P_87.right R := T_11 (R := Rᵐᵒᵖ) h64
  have h71r : P_71.right R := P_71_right_of_P_71_left_of_P_87_right h71l h87
  have h25 : P_25 R := T_75 (Or.inl h77)
  have h11' : P_11 Rᵐᵒᵖ := (SymmetricRingProperty.symmetric_iff' R P_11).mp h11
  have h25' : P_25 Rᵐᵒᵖ := (SymmetricRingProperty.symmetric_iff' R P_25).mp h25
  refine ⟨SemihereditarySerial.P_77_left_of_P_71_left (R := Rᵐᵒᵖ) h25' h11' h85 h71r, ?_⟩
  obtain ⟨κ, hκ, x, hsum, hid, hU⟩ := exists_family h77
  exact isNoetherianRing_of h11 h73 hsum hid hU fun l hl =>
    corner_principal (hid l) hl (hU l) fun a b ha hb =>
      rchain h25 h11 h85 h71r (isLocalIdempotent_of_chain (hid l) hl (hU l)) ha hb

/-- **Tuganbaev 11.75 (2)⟹(3), without the prime decomposition**: a semiprime left serial right
Noetherian ring is serial, Noetherian and hereditary on both sides. -/
theorem serial_noetherian_hereditary (h11 : P_11 R) (h77 : P_77.left R)
    (h64 : P_64.right R) :
    P_77.right R ∧ P_64.left R ∧ P_70.left R ∧ P_70.right R := by
  have : IsNoetherianRing Rᵐᵒᵖ := h64
  have h89 : P_89.right R := (T_116_mirror.mp (T_10 (R := Rᵐᵒᵖ) h64)).1
  have h71l : P_71.left R := P_71_left_of_P_73_left_of_P_77_left ⟨(T_100190 ⟨h11, h89⟩).1, h77⟩
  have h71r : P_71.right R :=
    P_71_right_of_P_71_left_of_P_87_right h71l (T_11 (R := Rᵐᵒᵖ) h64)
  obtain ⟨h77r, h64l⟩ := P_77_right_and_P_64_left h11 h77 h64
  exact ⟨h77r, h64l, T_204 ⟨h64l, h71l⟩, T_204 (R := Rᵐᵒᵖ) ⟨h64, h71r⟩⟩

end SerialSemiprimeNoeth

end DartLean
