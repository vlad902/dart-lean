module

public import DartLean.Slop.Annihilators.ACCAnnihilator
public import DartLean.Slop.Annihilators.Singular
public import DartLean.Slop.RingProperties.P_77.Def
public import DartLean.Slop.RingProperties.P_89.Def

@[expose] public section

universe u

namespace DartLean

/-! # Serial rings: ACC on right annihilators gives ACC on left annihilators

G. Puninski, *Serial Rings* (Kluwer 2001), **Corollary 5.4**: a (two-sided) serial ring with ACC
on right annihilators has ACC on left annihilators.  Puninski derives it from the existence of an
Artinian classical quotient ring (Prop. 4.23, 5.3).  Here it is proved **without any quotient ring
or prime-radical theory**, by an elementary induction on the columns of the Peirce decomposition:

* rows: idempotents `fᵢ` with `∑ fᵢ = 1` and every `fᵢ R` uniserial (from right serial,
  `exists_idempotents` applied to `Rᵐᵒᵖ`);
* columns: idempotents `xₗ` with `∑ xₗ = 1` and every `R xₗ` uniserial (from left serial);
* the right singular ideal `Z(R_R)` is nilpotent (Mewborn–Winton, from ACC on right
  annihilators), and it contains every `c ∈ R fᵢ` killing a nonzero `t ∈ fᵢ R` (`fᵢ R` uniserial
  makes `r(c)` essential).

For a left annihilator `l(X)`, a row `i` and a set `S` of columns, `M f x X S` is the set of
`a ∈ fᵢ R ∩ l(X)` supported on the columns `S`.  `wellFoundedGT_fam` shows these satisfy ACC, by
induction on `S`: adding a column `l`, once the part with `a xₗ = 0` has stabilised, a strictly
ascending chain gives `aⱼ ∈ Aⱼ₊₁ \ Aⱼ` with (column `l` uniserial) `aⱼ xₗ = cⱼ aⱼ₊₁ xₗ`,
`cⱼ ∈ fᵢ R fᵢ ∩ Z(R_R)`, and `a₀ ≡ c₀ ⋯ cₖ₋₁ aₖ` modulo the stable part — which vanishes once
`k` exceeds the nilpotency index (`core`).  Main result: `P_89_left_of_serial`. -/

namespace SerialAnn

open MulOpposite

variable {R : Type u} [Ring R]

section Decomp

/-- **Left serial decomposition, elementwise**: finitely many idempotents `xₗ` with `∑ xₗ = 1`
and every `R xₗ` uniserial (any two elements of `R xₗ` generate comparable left ideals). -/
theorem exists_idempotents (h : P_77.left R) :
    ∃ (κ : Type u) (_ : Fintype κ) (x : κ → R), ∑ l, x l = 1 ∧ (∀ l, IsIdempotentElem (x l)) ∧
      ∀ l (a b : R), (∃ r, a * x l = r * (b * x l)) ∨ (∃ r, b * x l = r * (a * x l)) := by
  classical
  obtain ⟨ι, g, hind, hsup, hch⟩ := h
  have h1 : (1 : R) ∈ ⨆ i, g i := hsup ▸ Submodule.mem_top
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp h1
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum g 1).mp hs
  refine ⟨s, inferInstance, fun l => (μ l : R), ?_, ?_, ?_⟩
  · rw [← hμ]
    exact Finset.sum_coe_sort s fun i => (μ i : R)
  · intro l
    have e1 : (μ l : R) = ∑ i ∈ s, (μ l : R) * (μ i : R) := by rw [← Finset.mul_sum, hμ, mul_one]
    rw [← Finset.add_sum_erase s _ l.property] at e1
    have e2 : (μ l : R) - μ l * μ l = ∑ i ∈ s.erase l, (μ l : R) * (μ i : R) :=
      sub_eq_of_eq_add' e1
    have hmem : (μ l : R) - μ l * μ l ∈ g l :=
      sub_mem (μ l).property (Ideal.mul_mem_left _ _ (μ l).property)
    have hmem' : (μ l : R) - μ l * μ l ∈ ⨆ i ∈ s.erase l, g i := by
      rw [e2]
      exact Submodule.sum_mem_biSup fun i _ => Ideal.mul_mem_left _ _ (μ i).property
    have hdis := hind.disjoint_biSup (x := (l : ι)) (y := ((s.erase l : Finset ι) : Set ι))
      (by simp)
    have h0 : (μ l : R) - μ l * μ l = 0 :=
      Submodule.disjoint_def.mp hdis _ hmem (by simpa [and_comm] using hmem')
    exact (sub_eq_zero.mp h0).symm
  · intro l a b
    have ha : a * (μ l : R) ∈ g l := Ideal.mul_mem_left _ _ (μ l).property
    have hb : b * (μ l : R) ∈ g l := Ideal.mul_mem_left _ _ (μ l).property
    rcases hch l (Ideal.span {a * (μ l : R)}) (Ideal.span {b * (μ l : R)})
      ((Ideal.span_singleton_le_iff_mem _).mpr ha) ((Ideal.span_singleton_le_iff_mem _).mpr hb)
      with h | h
    · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self _))
      exact Or.inl ⟨r, hr.symm⟩
    · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self _))
      exact Or.inr ⟨r, hr.symm⟩

/-- The right-handed reading of `exists_idempotents` for `Rᵐᵒᵖ`: if `x ∈ Rᵐᵒᵖ` makes
`Rᵐᵒᵖ x` uniserial, then any two `u, v ∈ (unop x) R` generate comparable right ideals. -/
theorem row_chain {x : Rᵐᵒᵖ}
    (hx : ∀ a b : Rᵐᵒᵖ, (∃ r, a * x = r * (b * x)) ∨ (∃ r, b * x = r * (a * x)))
    {u v : R} (hu : unop x * u = u) (hv : unop x * v = v) :
    (∃ r, u = v * r) ∨ (∃ r, v = u * r) := by
  have hu' : op u * x = op u := by rw [← op_unop x, ← op_mul, hu]
  have hv' : op v * x = op v := by rw [← op_unop x, ← op_mul, hv]
  rcases hx (op u) (op v) with ⟨r, hr⟩ | ⟨r, hr⟩
  · rw [hu', hv'] at hr
    exact Or.inl ⟨unop r, op_injective (by rw [hr, op_mul, op_unop])⟩
  · rw [hu', hv'] at hr
    exact Or.inr ⟨unop r, op_injective (by rw [hr, op_mul, op_unop])⟩

end Decomp

section Core

variable {κ : Type u}

/-- Row `f`, left annihilator of `X`, supported on the columns `S`. -/
def M (f : R) (x : κ → R) (X : Set R) (S : Finset κ) : Set R :=
  {a | f * a = a ∧ (∀ y ∈ X, a * y = 0) ∧ ∀ l ∉ S, a * x l = 0}

/-- The hypotheses of the core argument, for one row `f`. -/
structure Hyp [Fintype κ] (f : R) (x : κ → R) (I : Ideal Rᵐᵒᵖ) : Prop where
  idem : f * f = f
  sum : ∑ l, x l = 1
  col : ∀ l (a b : R), (∃ r, a * x l = r * (b * x l)) ∨ (∃ r, b * x l = r * (a * x l))
  nil : IsNilpotent I
  mulr : ∀ a ∈ I, ∀ r, a * r ∈ I
  sing : ∀ c t : R, c * f = c → f * t = t → t ≠ 0 → c * t = 0 → op c ∈ I

variable {f : R} {x : κ → R} {X : Set R} {S : Finset κ}

theorem M_mul {q a : R} (hq : f * q = q) (ha : a ∈ M f x X S) : q * a ∈ M f x X S :=
  ⟨by rw [← mul_assoc, hq], fun y hy => by rw [mul_assoc, ha.2.1 y hy, mul_zero],
    fun l hl => by rw [mul_assoc, ha.2.2 l hl, mul_zero]⟩

theorem M_sub {a b : R} (ha : a ∈ M f x X S) (hb : b ∈ M f x X S) : a - b ∈ M f x X S :=
  ⟨by rw [mul_sub, ha.1, hb.1], fun y hy => by rw [sub_mul, ha.2.1 y hy, hb.2.1 y hy, sub_zero],
    fun l hl => by rw [sub_mul, ha.2.2 l hl, hb.2.2 l hl, sub_zero]⟩

theorem M_add {a b : R} (ha : a ∈ M f x X S) (hb : b ∈ M f x X S) : a + b ∈ M f x X S :=
  ⟨by rw [mul_add, ha.1, hb.1], fun y hy => by rw [add_mul, ha.2.1 y hy, hb.2.1 y hy, add_zero],
    fun l hl => by rw [add_mul, ha.2.2 l hl, hb.2.2 l hl, add_zero]⟩

theorem M_zero : (0 : R) ∈ M f x X S :=
  ⟨mul_zero f, fun y _ => zero_mul y, fun _ _ => zero_mul _⟩

theorem M_subset_insert [DecidableEq κ] (l : κ) : M f x X S ⊆ M f x X (insert l S) :=
  fun _ ha => ⟨ha.1, ha.2.1, fun l' hl' => ha.2.2 l' fun h => hl' (Finset.mem_insert_of_mem h)⟩

theorem mem_M_of_insert [DecidableEq κ] {l : κ} {a : R} (ha : a ∈ M f x X (insert l S)) (hal : a * x l = 0) :
    a ∈ M f x X S := by
  refine ⟨ha.1, ha.2.1, fun l' hl' => ?_⟩
  by_cases h : l' = l
  · rw [h]; exact hal
  · exact ha.2.2 l' (by simp [h, hl'])

/-- With no columns allowed, the only element is `0`. -/
theorem M_empty [Fintype κ] (hsum : ∑ l, x l = 1) {a : R} (ha : a ∈ M f x X ∅) : a = 0 := by
  rw [← mul_one a, ← hsum, Finset.mul_sum]
  exact Finset.sum_eq_zero fun l _ => ha.2.2 l (Finset.notMem_empty l)

variable {I : Ideal Rᵐᵒᵖ}

/-- **The column step.**  A strictly ascending chain `Aⱼ = M f x (Y j) (insert l S)` whose
`l`-free part `M f x (Y j) S` is constant cannot exist. -/
theorem core [Fintype κ] [DecidableEq κ] (H : Hyp f x I) {l : κ} (Y : ℕ → Set R)
    (hlt : ∀ j, M f x (Y j) (insert l S) ⊂ M f x (Y (j + 1)) (insert l S))
    (hK : ∀ j, M f x (Y j) S = M f x (Y 0) S) : False := by
  set A : ℕ → Set R := fun j => M f x (Y j) (insert l S) with hA
  set K := M f x (Y 0) S with hKdef
  have hsub : ∀ j, A j ⊆ A (j + 1) := fun j => (hlt j).1
  have hKA : ∀ j, K ⊆ A j := fun j => by rw [← hK j]; exact M_subset_insert l
  have hKeq : ∀ j a, a ∈ A j → a * x l = 0 → a ∈ K := fun j a ha hal => by
    rw [← hK j]; exact mem_M_of_insert ha hal
  choose a ha hna using fun j => Set.exists_of_ssubset (hlt j)
  -- `a j ∈ A (j + 1) \ A j`
  have hfa : ∀ j, f * a j = a j := fun j => (ha j).1
  -- Claim 1: column `l` is uniserial, and the reverse comparison is impossible
  have c1 : ∀ j, ∃ c, c * f = c ∧ f * c = c ∧ c * (a (j + 1) * x l) = a j * x l := by
    intro j
    rcases H.col l (a j) (a (j + 1)) with ⟨r, hr⟩ | ⟨r, hr⟩
    · refine ⟨f * r * f, by rw [mul_assoc, H.idem], by rw [← mul_assoc, ← mul_assoc, H.idem], ?_⟩
      simp only [mul_assoc]
      rw [← mul_assoc f (a (j + 1)), hfa, ← hr, ← mul_assoc, hfa]
    · exfalso
      have hb : f * r * a j ∈ A (j + 1) := M_mul (by rw [← mul_assoc, H.idem]) (ha j)
      have hbx : f * r * a j * x l = a (j + 1) * x l := by
        simp only [mul_assoc]
        rw [← hr, ← mul_assoc, hfa]
      have hd : a (j + 1) - f * r * a j ∈ K :=
        hKeq (j + 2) _ (M_sub (ha (j + 1)) (hsub _ hb)) (by rw [sub_mul, hbx, sub_self])
      apply hna (j + 1)
      have := M_add (hKA (j + 1) hd) hb
      rwa [sub_add_cancel] at this
  choose c hcf hfc hc using c1
  -- Claim 2: `c j * a (j + 1) ≡ a j` modulo `K`
  have c2 : ∀ j, c j * a (j + 1) - a j ∈ K := fun j =>
    hKeq (j + 2) _ (M_sub (M_mul (hfc j) (ha (j + 1))) (hsub _ (ha j)))
      (by rw [sub_mul, mul_assoc, hc, sub_self])
  -- Claim 3: `c j` lies in the right singular ideal
  have c3 : ∀ j, op (c j) ∈ I := by
    intro j
    have h1 : c j * a (j + 1) ∈ A (j + 1) := by
      have := M_add (hKA (j + 1) (c2 j)) (ha j)
      rwa [sub_add_cancel] at this
    have : ¬ ∀ y ∈ Y (j + 1), a (j + 1) * y = 0 := fun hy =>
      hna (j + 1) ⟨(ha (j + 1)).1, hy, (ha (j + 1)).2.2⟩
    push Not at this
    obtain ⟨y, hy, hne⟩ := this
    exact H.sing (c j) (a (j + 1) * y) (hcf j) (by rw [← mul_assoc, hfa]) hne
      (by rw [← mul_assoc]; exact h1.2.1 y hy)
  -- Claim 4: `a 0 ≡ p * a j` modulo `K` with `op p ∈ I ^ j`
  have c4 : ∀ j, ∃ p, f * p = p ∧ op p ∈ I ^ j ∧ a 0 - p * a j ∈ K := by
    intro j
    induction j with
    | zero =>
      refine ⟨f, H.idem, ?_, ?_⟩
      · rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
      · rw [hfa, sub_self]; exact M_zero
    | succ j ih =>
      obtain ⟨p, hp, hpI, hpK⟩ := ih
      refine ⟨p * c j, by rw [← mul_assoc, hp], ?_, ?_⟩
      · rw [op_mul]
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · rw [zero_add, Submodule.pow_one]; exact H.mulr _ (c3 0) _
        · rw [Submodule.pow_succ' I hj.ne']
          exact Submodule.mul_mem_mul (c3 j) hpI
      · have e : a 0 - p * c j * a (j + 1) = (a 0 - p * a j) - p * (c j * a (j + 1) - a j) := by
          noncomm_ring
        rw [e]
        exact M_sub hpK (M_mul hp (c2 j))
  obtain ⟨k, hk⟩ := H.nil
  obtain ⟨p, -, hpI, hpK⟩ := c4 k
  have hp0 : p = 0 := by
    have : op p ∈ (⊥ : Ideal Rᵐᵒᵖ) := by rw [← Ideal.zero_eq_bot, ← hk]; exact hpI
    exact op_injective ((Submodule.mem_bot _).mp this)
  apply hna 0
  have := hKA 0 hpK
  rwa [hp0, zero_mul, sub_zero] at this

/-- The row-`f`, columns-`S` left annihilators, as a subposet of `Set R`. -/
abbrev Fam (f : R) (x : κ → R) (S : Finset κ) : Type u :=
  {A : Set R // ∃ X : Set R, A = M f x X S}

/-- **ACC for the row-`f` left annihilators supported on the columns `S`**, by induction on
`S`. -/
theorem wellFoundedGT_fam [Fintype κ] (H : Hyp f x I) (S : Finset κ) :
    WellFoundedGT (Fam f x S) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have : Subsingleton (Fam f x ∅) := ⟨fun A B => by
      obtain ⟨A, X, rfl⟩ := A
      obtain ⟨B, X', rfl⟩ := B
      have h0 : ∀ X'' : Set R, M f x X'' ∅ = {0} := fun X'' =>
        Set.eq_singleton_iff_unique_mem.mpr ⟨M_zero, fun _ h => M_empty H.sum h⟩
      exact Subtype.ext (by simp only [h0])⟩
    infer_instance
  | insert l S hlS ih =>
    rw [WellFoundedGT, RelEmbedding.wellFounded_iff_isEmpty]
    refine ⟨fun g => ?_⟩
    choose X hX using fun j => (g j).property
    have hlt : ∀ j, M f x (X j) (insert l S) ⊂ M f x (X (j + 1)) (insert l S) := by
      intro j
      have : g j < g (j + 1) := g.map_rel_iff.mpr (Nat.lt_succ_self j)
      rw [← hX, ← hX]
      exact Subtype.coe_lt_coe.mpr this
    let h : ℕ →o Fam f x S := ⟨fun j => ⟨M f x (X j) S, X j, rfl⟩,
      monotone_nat_of_le_succ fun j a ha =>
        mem_M_of_insert ((hlt j).1 (M_subset_insert l ha)) (ha.2.2 l hlS)⟩
    obtain ⟨k0, hk0⟩ := WellFoundedGT.monotone_chain_condition h
    refine core H (l := l) (S := S) (fun j => X (k0 + j)) (fun j => hlt (k0 + j)) fun j => ?_
    have := congrArg Subtype.val (hk0 (k0 + j) (Nat.le_add_right k0 j))
    simpa [h] using this.symm

end Core

/-- In a right uniserial row `f R` (`f` idempotent), an element `c ∈ R f` killing some nonzero
`t ∈ f R` has an essential right annihilator: `op c` lies in the singular ideal of `Rᵐᵒᵖ`. -/
theorem op_mem_singular {f : R}
    (hrow : ∀ u v : R, f * u = u → f * v = v → (∃ r, u = v * r) ∨ (∃ r, v = u * r))
    (hidem : f * f = f) {c t : R} (hcf : c * f = c) (hft : f * t = t) (ht : t ≠ 0)
    (hct : c * t = 0) : op c ∈ singularSubmodule Rᵐᵒᵖ Rᵐᵒᵖ := by
  rw [mem_singularSubmodule_self]
  intro K hK
  obtain ⟨z, hzK, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  rw [Submodule.ne_bot_iff]
  by_cases hcs : c * unop z = 0
  · refine ⟨z, ⟨mem_leftAnnihilator_singleton.mpr ?_, hzK⟩, hz0⟩
    rw [← op_unop z, ← op_mul, hcs, op_zero]
  · have hfs : f * unop z ≠ 0 := fun h => hcs (by rw [← hcf, mul_assoc, h, mul_zero])
    rcases hrow t (f * unop z) hft (by rw [← mul_assoc, hidem]) with ⟨r, hr⟩ | ⟨r, hr⟩
    · refine ⟨op r * z, ⟨mem_leftAnnihilator_singleton.mpr ?_, K.smul_mem _ hzK⟩, ?_⟩
      · have e : c * (unop z * r) = 0 := by
          rw [← hcf, mul_assoc, ← mul_assoc f, ← hr, hct]
        rw [← op_unop z, ← op_mul, ← op_mul, e, op_zero]
      · intro h0
        apply ht
        rw [hr, mul_assoc]
        have : unop z * r = 0 := by
          have := congrArg unop h0
          simpa using this
        rw [this, mul_zero]
    · exact absurd (by rw [← hcf, mul_assoc, hr, ← mul_assoc, hct, zero_mul]) hcs

/-- **Puninski, *Serial Rings*, Corollary 5.4** (elementary proof): a two-sided serial ring with
ACC on right annihilators has ACC on left annihilators. -/
theorem P_89_left_of_serial (h77l : P_77.left R) (h77r : P_77.right R)
    (h89 : P_89.right R) : P_89.left R := by
  classical
  obtain ⟨κ, _, x, hxsum, -, hxcol⟩ := exists_idempotents h77l
  obtain ⟨ι, _, e, hesum, heidem, hechain⟩ := exists_idempotents (R := Rᵐᵒᵖ) h77r
  set I : Ideal Rᵐᵒᵖ := singularSubmodule Rᵐᵒᵖ Rᵐᵒᵖ
  have hnil : IsNilpotent I :=
    isNilpotent_of_wellFoundedGT_leftAnnihilator
      (wellFoundedGT_leftAnnihilatorPoset (R := Rᵐᵒᵖ) h89)
      (fun a ha r => mem_singularSubmodule_self.mpr
        (IsEssential.mono (leftAnnihilator_singleton_le_mul_right a r)
          (mem_singularSubmodule_self.mp ha)))
      (fun a ha => mem_singularSubmodule_self.mp ha)
  have hidem : ∀ i, unop (e i) * unop (e i) = unop (e i) := fun i => by
    rw [← unop_mul, (heidem i).eq]
  have H : ∀ i, Hyp (unop (e i)) x I := fun i =>
    { idem := hidem i
      sum := hxsum
      col := hxcol
      nil := hnil
      mulr := fun a ha r => mem_singularSubmodule_self.mpr
        (IsEssential.mono (leftAnnihilator_singleton_le_mul_right a r)
          (mem_singularSubmodule_self.mp ha))
      sing := fun c t hcf hft ht hct =>
        op_mem_singular (fun u v hu hv => row_chain (hechain i) hu hv) (hidem i) hcf hft ht hct }
  have hsum1 : ∑ i, unop (e i) = 1 := by
    rw [← Finset.unop_sum, hesum, unop_one]
  intro F hann hmono
  choose X hX using hann
  have hmem : ∀ n a, a ∈ F n ↔ ∀ y ∈ X n, a * y = 0 := fun n a => by rw [hX n]; rfl
  have hchain : ∀ i, ∃ k, ∀ m, k ≤ m →
      M (unop (e i)) x (X k) Finset.univ = M (unop (e i)) x (X m) Finset.univ := by
    intro i
    have := wellFoundedGT_fam (H i) Finset.univ
    let h : ℕ →o Fam (unop (e i)) x Finset.univ :=
      ⟨fun n => ⟨M (unop (e i)) x (X n) Finset.univ, X n, rfl⟩,
        monotone_nat_of_le_succ fun n a ha =>
          ⟨ha.1, (hmem (n + 1) a).mp (hmono n ((hmem n a).mpr ha.2.1)), ha.2.2⟩⟩
    obtain ⟨k, hk⟩ := WellFoundedGT.monotone_chain_condition h
    exact ⟨k, fun m hm => congrArg Subtype.val (hk m hm)⟩
  choose k hk using hchain
  set N := Finset.univ.sup k
  refine ⟨N, fun a ha => (hmem N a).mpr fun y hy => ?_⟩
  have ha' := (hmem (N + 1) a).mp ha
  rw [← one_mul a, ← hsum1, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hki : k i ≤ N := Finset.le_sup (Finset.mem_univ i)
  have hin : unop (e i) * a ∈ M (unop (e i)) x (X (N + 1)) Finset.univ :=
    ⟨by rw [← mul_assoc, hidem], fun y hy => by rw [mul_assoc, ha' y hy, mul_zero],
      fun l hl => absurd (Finset.mem_univ l) hl⟩
  rw [← hk i (N + 1) (by omega), hk i N hki] at hin
  exact hin.2.1 y hy

end SerialAnn

end DartLean
