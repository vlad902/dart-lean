module

public import DartLean.Slop.Radicals.TNilpotent
public import DartLean.Slop.RingTheorems.T_100443
public import DartLean.Slop.QuasiFrobenius.MininjectiveKasch
public import DartLean.Slop.CSContinuous.ContinuousKaschSocle
public import DartLean.Slop.QuasiFrobenius.PFRing
public import DartLean.Slop.RingProperties.P_107.Def
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.RingProperties.P_81.Def
public import DartLean.Slop.RingTheorems.T_106
public import DartLean.Slop.RingTheorems.T_93
public import Mathlib.Tactic.ENatToNat

@[expose] public section

universe u

namespace DartLean

/-! # Left perfect, right simple-injective, countable rings

Helpers for `T_101030`.

* `PerfectSICountable.isNilpotent_of_fg` (any ring): if `J` is a left T-nilpotent two-sided ideal
  and `J = F + J²` for a finitely generated **right** ideal `F = Σ x R` (`x ∈ X`, `X` finite), then
  `J` is nilpotent.  Write `J^k = Σ_{|w| = k} x_w R + J^{k+1}` for the words `x_w` in `X`.  The
  nonzero words form a finitely branching tree closed under prefixes; an infinite branch would be
  a sequence in `J` with no vanishing initial product (König), so every word of some length `N`
  vanishes, `J^N = J^{N+1}`, and Nakayama for left T-nilpotent ideals gives `J^N = 0`.  (This is
  the nilpotence half of Osofsky's lemma, Nicholson–Yousif, *Quasi-Frobenius Rings*, Lemma 6.50,
  proved without Björk's theorem.)
-/

namespace PerfectSICountable

variable {R : Type u} [Ring R]

/-- The additive subgroup `Σ_{|w| = k} x_w R + J^{k+1}`. -/
def wordSpan (J : Ideal R) (X : Finset R) (k : ℕ) : AddSubgroup R :=
  AddSubgroup.closure {z | ∃ w : List R, (∀ a ∈ w, a ∈ X) ∧ w.length = k ∧ ∃ r, z = w.prod * r} ⊔
    (J ^ (k + 1)).toAddSubgroup

variable {J : Ideal R} [J.IsTwoSided] {X : Finset R}

theorem mem_wordSpan (hX : ∀ x ∈ X, x ∈ J)
    (hgen : ∀ y ∈ J, ∃ c : R → R, y - ∑ x ∈ X, x * c x ∈ J ^ 2) :
    ∀ k : ℕ, ∀ y ∈ J ^ (k + 1), y ∈ wordSpan J X (k + 1) := by
  -- the key step: `w.prod * j` for `|w| = k`, `j ∈ J`
  have hstep : ∀ (k : ℕ) (w : List R), (∀ a ∈ w, a ∈ X) → w.length = k → ∀ j ∈ J,
      w.prod * j ∈ wordSpan J X (k + 1) := by
    intro k w hw hlen j hj
    obtain ⟨c, hc⟩ := hgen j hj
    have hsplit : w.prod * j = ∑ x ∈ X, (w ++ [x]).prod * c x +
        w.prod * (j - ∑ x ∈ X, x * c x) := by
      simp only [List.prod_append, List.prod_singleton, mul_sub, Finset.mul_sum, mul_assoc]
      abel
    rw [hsplit]
    refine add_mem (AddSubgroup.mem_sup_left (sum_mem fun x hx => AddSubgroup.subset_closure
      ⟨w ++ [x], ?_, by simp [hlen], c x, rfl⟩)) (AddSubgroup.mem_sup_right ?_)
    · intro a ha
      rcases List.mem_append.mp ha with h | h
      · exact hw a h
      · rw [List.mem_singleton.mp h]; exact hx
    · change _ ∈ J ^ (k + 1 + 1)
      have hw' : w.prod ∈ J ^ k := hlen ▸ Ideal.list_prod_mem_pow (l := w) fun a ha => hX a (hw a ha)
      rw [show k + 1 + 1 = k + 2 by ring, Ideal.IsTwoSided.pow_add]
      exact Submodule.mul_mem_mul hw' hc
  intro k
  induction k with
  | zero =>
    intro y hy
    rw [zero_add, Submodule.pow_one] at hy
    simpa using hstep 0 [] (by simp) rfl y hy
  | succ k ih =>
    intro y hy
    rw [Submodule.pow_succ] at hy
    refine Submodule.mul_induction_on hy (fun a ha b hb => ?_) (fun _ _ => add_mem)
    obtain ⟨g, hg, q, hq, rfl⟩ := AddSubgroup.mem_sup.mp (ih a ha)
    rw [add_mul]
    clear ha
    refine add_mem ?_ (AddSubgroup.mem_sup_right ?_)
    · induction hg using AddSubgroup.closure_induction with
      | mem z hz =>
        obtain ⟨w, hw, hlen, r, rfl⟩ := hz
        rw [mul_assoc]
        exact hstep (k + 1) w hw hlen _ (Ideal.mul_mem_left J r hb)
      | zero => rw [zero_mul]; exact zero_mem _
      | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
      | neg x _ hx => rw [neg_mul]; exact neg_mem hx
    · change q * b ∈ J ^ (k + 1 + 1 + 1)
      rw [Submodule.pow_succ]
      exact Submodule.mul_mem_mul hq hb

omit [J.IsTwoSided] in
/-- König's lemma for the word tree: under left T-nilpotence, all words of some length vanish. -/
theorem exists_words_eq_zero (hX : ∀ x ∈ X, x ∈ J) (hT : IsLeftTNilpotent J) :
    ∃ N : ℕ, ∀ w : List R, (∀ a ∈ w, a ∈ X) → w.length = N → w.prod = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  let Ext : List R → ℕ → Prop := fun w n =>
    ∃ v : List R, (∀ a ∈ v, a ∈ X) ∧ v.length = n ∧ (w ++ v).prod ≠ 0
  have hmono : ∀ w n d, Ext w (n + d) → Ext w n := by
    rintro w n d ⟨v, hv, hlen, hne⟩
    refine ⟨v.take n, fun a ha => hv a (List.mem_of_mem_take ha), by simp [hlen], fun h0 => hne ?_⟩
    rw [← List.take_append_drop n v, ← List.append_assoc, List.prod_append, h0, zero_mul]
  have hstep : ∀ w, (∀ n, Ext w n) → ∃ i, i ∈ X ∧ ∀ n, Ext (w ++ [i]) n := by
    intro w hw
    by_contra hno
    push Not at hno
    choose! n hn using hno
    obtain ⟨v, hv, hlen, hne⟩ := hw (X.sup n + 1)
    obtain ⟨i, v', rfl⟩ : ∃ i v', v = i :: v' := by
      cases v with
      | nil => simp at hlen
      | cons i v' => exact ⟨i, v', rfl⟩
    have hiX : i ∈ X := hv i List.mem_cons_self
    have hE : Ext (w ++ [i]) (X.sup n) :=
      ⟨v', fun a ha => hv a (List.mem_cons_of_mem i ha), by simpa using hlen,
        by simpa using hne⟩
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := n) hiX)
    exact hn i hiX (hmono _ _ d (hd ▸ hE))
  choose! nxt hnxtX hnxt using hstep
  let seqW : ℕ → List R := fun n => Nat.rec [] (fun _ w => w ++ [nxt w]) n
  have hseq_succ : ∀ n, seqW (n + 1) = seqW n ++ [nxt (seqW n)] := fun n => rfl
  have hgood : ∀ n, ∀ m, Ext (seqW n) m := by
    intro n
    induction n with
    | zero =>
      intro m
      obtain ⟨w, hw, hlen, hne⟩ := hcon m
      exact ⟨w, hw, hlen, by simpa [seqW] using hne⟩
    | succ n ih => rw [hseq_succ]; exact hnxt _ ih
  set f : ℕ → R := fun n => nxt (seqW n) with hf
  have hofFn : ∀ n, seqW (n + 1) = List.ofFn (fun i : Fin (n + 1) => f i) := by
    intro n
    induction n with
    | zero => simp [hf, seqW]
    | succ n ih =>
      rw [List.ofFn_succ_last]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [← ih]
  obtain ⟨n, hn⟩ := (isLeftTNilpotent_iff_old.mp hT) f fun i => hX _ (hnxtX _ (hgood i))
  obtain ⟨v, -, hv0, hne⟩ := hgood (n + 1) 0
  rw [List.length_eq_zero_iff] at hv0
  subst hv0
  rw [List.append_nil, hofFn] at hne
  exact hne hn

/-- **Nilpotence from `J = F + J²`.**  A left T-nilpotent two-sided ideal `J` with
`J ⊆ Σ_{x ∈ X} x R + J²` (`X ⊆ J` finite) is nilpotent. -/
theorem isNilpotent_of_fg (hX : ∀ x ∈ X, x ∈ J) (hT : IsLeftTNilpotent J)
    (hgen : ∀ y ∈ J, ∃ c : R → R, y - ∑ x ∈ X, x * c x ∈ J ^ 2) : IsNilpotent J := by
  obtain ⟨N, hN⟩ := exists_words_eq_zero hX hT
  -- every word of length `N + 1` vanishes too
  have hN1 : ∀ w : List R, (∀ a ∈ w, a ∈ X) → w.length = N + 1 → w.prod = 0 := by
    intro w hw hlen
    rw [← List.take_append_drop N w, List.prod_append,
      hN _ (fun a ha => hw a (List.mem_of_mem_take ha)) (by simp [hlen]), zero_mul]
  have hle : J ^ (N + 1) ≤ J ^ (N + 1 + 1) := by
    intro y hy
    have hy' := mem_wordSpan hX hgen N y hy
    have hcl : AddSubgroup.closure {z | ∃ w : List R, (∀ a ∈ w, a ∈ X) ∧ w.length = N + 1 ∧
        ∃ r, z = w.prod * r} = ⊥ := by
      rw [AddSubgroup.closure_eq_bot_iff]
      rintro z ⟨w, hw, hlen, r, rfl⟩
      rw [hN1 w hw hlen, zero_mul]; rfl
    rw [wordSpan, hcl, bot_sup_eq] at hy'
    exact hy'
  refine ⟨N + 1, ?_⟩
  rw [Submodule.zero_eq_bot]
  by_contra hne
  have : Nontrivial ↥(J ^ (N + 1)) := Submodule.nontrivial_iff_ne_bot.mpr hne
  refine smul_top_ne_top_of_isLeftTNilpotent hT (M := ↥(J ^ (N + 1))) ?_
  refine eq_top_iff.mpr fun z _ => ?_
  have hz : (z : R) ∈ J * J ^ (N + 1) := by
    rw [← Ideal.IsTwoSided.pow_succ]; exact hle z.property
  have hmulle : J * J ^ (N + 1) ≤ J ^ (N + 1) :=
    Submodule.mul_le.mpr fun a _ b hb => Ideal.mul_mem_left _ a hb
  have key : ∀ y (hy : y ∈ J * J ^ (N + 1)) (hy' : y ∈ J ^ (N + 1)),
      (⟨y, hy'⟩ : ↥(J ^ (N + 1))) ∈ J • (⊤ : Submodule R ↥(J ^ (N + 1))) := by
    intro y hy
    induction hy using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      intro _
      exact Submodule.smul_mem_smul ha (Submodule.mem_top : (⟨b, hb⟩ : ↥(J ^ (N + 1))) ∈ ⊤)
    | add x hx y hy ihx ihy =>
      intro _
      have hx' : x ∈ J ^ (N + 1) := hmulle hx
      have hy'' : y ∈ J ^ (N + 1) := hmulle hy
      exact add_mem (ihx hx') (ihy hy'')
  exact key _ hz z.property

section Counting

variable {A : Type u} [Ring A]

/-- **The counting step.**  In a countable, semiperfect, left Kasch, left simple-injective ring,
`J/J²` is finitely generated as a left module: `J ⊆ Σ_{x ∈ X} A x + J²` for a finite `X ⊆ J`.

If not, some local idempotent `e` of a complete family has `eJ` not finitely generated modulo `J²`,
so there are `uₙ ∈ eJ` with `uₙ ∉ Σ_{i<n} A uᵢ + J²`.  Let `k` generate a minimal left ideal with
`l(k) = {s | s e ∈ J}` (left Kasch).  In `A/J²` the cyclic submodules `A ūₙ` are independent, and
`s ūₙ ↦ s k` is well defined on each of them.  For `B ⊆ ℕ`, summing these maps over `n ∈ B` gives a
map from a left ideal `T ⊇ J²` to `A` with image inside the simple left ideal `A k`, hence (left
simple-injectivity) right multiplication by some `c_B`, with `uₙ c_B ≠ 0 ↔ n ∈ B`.  So
`Set ℕ ↪ A`, contradicting countability.  (This replaces the Erdős–Kaplansky argument of
Nicholson–Yousif, *Quasi-Frobenius Rings*, Proposition 6.52, by plain counting.) -/
theorem exists_fg_of_countable [Countable A] (hsi : P_107.left A) (h25 : P_25 A)
    (hK : P_81.left A) :
    ∃ X : Finset A, (∀ x ∈ X, x ∈ Ring.jacobson A) ∧
      Ring.jacobson A ≤ Submodule.span A (X : Set A) ⊔ Ring.jacobson A ^ 2 := by
  classical
  have hsi' : ∀ (T : Ideal A) (f : T →ₗ[A] A), IsSimpleModule A (LinearMap.range f) →
      IdealHomExtension.Extends f := hsi
  set Jt := Ring.jacobson A with hJt
  set J2 : Ideal A := Jt ^ 2 with hJ2def
  have hJJ : ∀ a b, a ∈ Jt → b ∈ Jt → a * b ∈ J2 := fun a b ha hb => by
    rw [hJ2def, Submodule.pow_succ, Submodule.pow_one]; exact Submodule.mul_mem_mul ha hb
  by_contra hcon
  obtain ⟨n, e, hc, hloc⟩ := DuoPInjective.exists_completeOrthogonalIdempotents_of_P_25 h25
  -- some corner `e i J` is not finitely generated modulo `J²`
  obtain ⟨i, hi⟩ : ∃ i, ∀ X : Finset A, (∀ x ∈ X, x ∈ Jt ∧ e i * x = x) →
      ∃ v, v ∈ Jt ∧ e i * v = v ∧ v ∉ Submodule.span A (X : Set A) ⊔ J2 := by
    by_contra h
    push Not at h
    choose X hX hcov using h
    apply hcon
    refine ⟨Finset.univ.biUnion X, fun x hx => ?_, fun y hy => ?_⟩
    · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hx
      exact (hX j x hj).1
    · have hy' : y = ∑ j, e j * y := by rw [← Finset.sum_mul, hc.complete, one_mul]
      rw [hy']
      refine sum_mem fun j _ => ?_
      have hmem := hcov j (e j * y) (Ideal.mul_mem_left _ _ hy)
        (by rw [← mul_assoc, (hc.idem j).eq])
      have hle : Submodule.span A (X j : Set A) ⊔ J2 ≤
          Submodule.span A ((Finset.univ.biUnion X : Finset A) : Set A) ⊔ J2 :=
        sup_le_sup_right (Submodule.span_mono fun x hx =>
          Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hx⟩) _
      exact hle hmem
  obtain ⟨ε, he, hi⟩ : ∃ ε : A, IsLocalIdempotent ε ∧ ∀ X : Finset A,
      (∀ x ∈ X, x ∈ Jt ∧ ε * x = x) →
      ∃ v, v ∈ Jt ∧ ε * v = v ∧ v ∉ Submodule.span A (X : Set A) ⊔ J2 := ⟨e i, hloc i, hi⟩
  -- the Kasch element
  obtain ⟨k, hkatom, hkiff⟩ :=
    MinInjKasch.exists_kasch_elem hK (isMaximal_topKernel_of_isLocalIdempotent he)
  have hk : ∀ s : A, s * k = 0 ↔ s * ε ∈ Jt := fun s => (hkiff s).trans mem_topKernel
  have hk0 : k ≠ 0 := fun h => he.not_mem_jacobson (by
    rw [← one_mul ε]; exact (hk 1).mp (by rw [h, mul_zero]))
  -- the sequence `u`
  choose! pick hpickJ hpicke hpicknot using hi
  obtain ⟨Xs, hXs0, hXs_succ⟩ : ∃ Xs : ℕ → Finset A, Xs 0 = ∅ ∧
      ∀ m, Xs (m + 1) = insert (pick (Xs m)) (Xs m) :=
    ⟨fun m => Nat.rec ∅ (fun _ X => insert (pick X) X) m, rfl, fun _ => rfl⟩
  have hXsgood : ∀ m, ∀ x ∈ Xs m, x ∈ Jt ∧ ε * x = x := by
    intro m
    induction m with
    | zero => rw [hXs0]; exact fun x hx => (Finset.notMem_empty x hx).elim
    | succ m ih =>
      rw [hXs_succ]
      intro x hx
      rcases Finset.mem_insert.mp hx with h | hx
      · rw [h]; exact ⟨hpickJ _ ih, hpicke _ ih⟩
      · exact ih x hx
  obtain ⟨u, hu⟩ : ∃ u : ℕ → A, ∀ m, u m = pick (Xs m) := ⟨fun m => pick (Xs m), fun _ => rfl⟩
  have huJ : ∀ m, u m ∈ Jt := fun m => hu m ▸ hpickJ _ (hXsgood m)
  have hue : ∀ m, ε * u m = u m := fun m => hu m ▸ hpicke _ (hXsgood m)
  have hunot : ∀ m, u m ∉ Submodule.span A (Xs m : Set A) ⊔ J2 := fun m =>
    hu m ▸ hpicknot _ (hXsgood m)
  have hmemXs : ∀ m, ∀ j < m, u j ∈ Xs m := by
    intro m
    induction m with
    | zero => intro j hj; exact absurd hj (Nat.not_lt_zero j)
    | succ m ih =>
      intro j hj
      rw [hXs_succ]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
      · exact Finset.mem_insert_of_mem (ih j h)
      · rw [h, hu]; exact Finset.mem_insert_self _ _
  have hkey : ∀ m (s : A), s * u m ∈ Submodule.span A (Xs m : Set A) ⊔ J2 → s * ε ∈ Jt := by
    intro m s hs
    by_contra hse
    obtain ⟨t, ht⟩ := ContKasch.exists_sub_mem_of_not_mem he hse
    apply hunot m
    have h1 : (t * (s * ε)) * u m = t * (s * u m) := by simp only [mul_assoc, hue]
    have hdec : u m = (ε - t * (s * ε)) * u m + t * (s * u m) := by
      rw [sub_mul, hue m, h1]; abel
    rw [hdec]
    exact add_mem (Submodule.mem_sup_right (hJJ _ _ ht (huJ m)))
      (Submodule.smul_mem _ t hs)
  have hJ2 : ∀ m (s : A), s * ε ∈ Jt → s * u m ∈ J2 := fun m s h => by
    rw [← hue m, ← mul_assoc]; exact hJJ _ _ h (huJ m)
  -- the quotient `A / J²` and the cyclic submodules `W m = A ū_m`
  let π : A →ₗ[A] A ⧸ J2 := J2.mkQ
  let f : ℕ → (A →ₗ[A] A ⧸ J2) := fun m => LinearMap.toSpanSingleton A _ (π (u m))
  let W : ℕ → Submodule A (A ⧸ J2) := fun m => LinearMap.range (f m)
  have hf_apply : ∀ m s, f m s = π (s * u m) := fun m s => by
    simp only [f, LinearMap.toSpanSingleton_apply]
    rw [← map_smul, smul_eq_mul]
  have hkerle : ∀ m, LinearMap.ker (f m) ≤ LinearMap.ker (LinearMap.toSpanSingleton A A k) := by
    intro m s hs
    rw [LinearMap.mem_ker, hf_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hs
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul, hk]
    exact hkey m s (Submodule.mem_sup_right hs)
  let ψ : ∀ m, W m →ₗ[A] A := fun m =>
    ((LinearMap.ker (f m)).liftQ (LinearMap.toSpanSingleton A A k) (hkerle m)).comp
      (f m).quotKerEquivRange.symm.toLinearMap
  have hψ : ∀ m s, ψ m ⟨f m s, LinearMap.mem_range_self _ s⟩ = s * k := by
    intro m s
    change (LinearMap.ker (f m)).liftQ _ (hkerle m)
      ((f m).quotKerEquivRange.symm ⟨f m s, _⟩) = _
    rw [LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply,
      LinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hψ' : ∀ m (z : W m), ψ m z ∈ Ideal.span {k} := by
    rintro m ⟨_, s, rfl⟩
    rw [hψ]
    exact Ideal.mul_mem_left _ s (Ideal.mem_span_singleton_self k)
  -- independence
  have hWle : ∀ m, ∀ j < m, W j ≤ (Submodule.span A (Xs m : Set A)).map π := by
    rintro m j hj _ ⟨s, rfl⟩
    rw [hf_apply]
    exact Submodule.mem_map_of_mem (Submodule.smul_mem _ s (Submodule.subset_span (hmemXs m j hj)))
  have hdisj : ∀ m, Disjoint (W m) ((Finset.range m).sup W) := by
    intro m
    rw [Submodule.disjoint_def]
    rintro _ ⟨s, rfl⟩ hz
    have hle : (Finset.range m).sup W ≤ (Submodule.span A (Xs m : Set A)).map π :=
      Finset.sup_le fun j hj => hWle m j (Finset.mem_range.mp hj)
    have h1 : s * u m ∈ Submodule.span A (Xs m : Set A) ⊔ J2 := by
      have h2 : s * u m ∈ ((Submodule.span A (Xs m : Set A)).map π).comap π := by
        have := hle hz
        rw [hf_apply] at this
        exact this
      rwa [Submodule.comap_map_mkQ, sup_comm] at h2
    rw [hf_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hJ2 m s (hkey m s h1)
  have hind : iSupIndep W := iSupIndep_nat_of_disjoint_sup_range W hdisj
  -- the maps `λ_B`
  let L := DFinsupp.lsum ℕ fun m => (W m).subtype
  let E₀ := LinearEquiv.ofInjective L hind.dfinsupp_lsum_injective
  have hrange : LinearMap.range L = ⨆ m, W m := (Submodule.iSup_eq_range_dfinsupp_lsum W).symm
  let E' : (Π₀ m, W m) ≃ₗ[A] ↥(⨆ m, W m) := E₀.trans (LinearEquiv.ofEq _ _ hrange)
  let comps : Set ℕ → ∀ m, W m →ₗ[A] A := fun B m => if m ∈ B then ψ m else 0
  let Φ : Set ℕ → (↥(⨆ m, W m) →ₗ[A] A) := fun B =>
    (DFinsupp.lsum ℕ (comps B)).comp E'.symm.toLinearMap
  have hmemW : ∀ m {z}, z ∈ W m → z ∈ ⨆ j, W j := fun m _ hz => Submodule.mem_iSup_of_mem m hz
  have hE' : ∀ m z (hz : z ∈ W m), E'.symm ⟨z, hmemW m hz⟩ = DFinsupp.single m ⟨z, hz⟩ := by
    intro m z hz
    rw [LinearEquiv.symm_apply_eq]
    apply Subtype.ext
    change z = L (DFinsupp.single m ⟨z, hz⟩)
    simp [L]
  have hΦ : ∀ B m z (hz : z ∈ W m), Φ B ⟨z, hmemW m hz⟩ = comps B m ⟨z, hz⟩ := by
    intro B m z hz
    change DFinsupp.lsum ℕ (comps B) (E'.symm ⟨z, hmemW m hz⟩) = _
    rw [hE' m z hz, DFinsupp.lsum_single]
  let T : Ideal A := (⨆ m, W m).comap π
  let lam : Set ℕ → (T →ₗ[A] A) := fun B =>
    (Φ B).comp (π.restrict (p := T) (q := ⨆ m, W m) fun _ hx => hx)
  have hzW : ∀ m, π (u m) ∈ W m := fun m => ⟨1, by rw [hf_apply, one_mul]⟩
  have hu_mem : ∀ m, u m ∈ T := fun m => hmemW m (hzW m)
  have hlam : ∀ B m, lam B ⟨u m, hu_mem m⟩ = if m ∈ B then k else 0 := by
    intro B m
    change Φ B ⟨π (u m), hmemW m (hzW m)⟩ = _
    rw [hΦ B m _ (hzW m)]
    have hz : (⟨π (u m), hzW m⟩ : W m) = ⟨f m 1, LinearMap.mem_range_self _ 1⟩ :=
      Subtype.ext (show π (u m) = f m 1 by rw [hf_apply, one_mul])
    rw [hz]
    simp only [comps]
    split_ifs
    · rw [hψ, one_mul]
    · rfl
  have hrange_le : ∀ B, LinearMap.range (lam B) ≤ Ideal.span {k} := by
    rintro B _ ⟨x, rfl⟩
    change DFinsupp.lsum ℕ (comps B) (E'.symm _) ∈ _
    generalize E'.symm _ = d
    induction d using DFinsupp.induction with
    | h0 => simp
    | ha j b p _ _ ih =>
      rw [map_add, DFinsupp.lsum_single]
      refine add_mem ?_ ih
      simp only [comps]
      split_ifs
      · exact hψ' j b
      · simp
  have hext : ∀ B, ∃ c : A, ∀ x : T, lam B x = (x : A) * c := by
    intro B
    rcases hkatom.le_iff.mp (hrange_le B) with h | h
    · refine ⟨0, fun x => ?_⟩
      rw [mul_zero]
      have hx := LinearMap.mem_range_self (lam B) x
      rw [h] at hx
      exact (Submodule.mem_bot _).mp hx
    · obtain ⟨g, hg⟩ := hsi' T (lam B) (by rw [h]; exact isSimpleModule_iff_isAtom.mpr hkatom)
      refine ⟨g 1, fun x => ?_⟩
      rw [← hg x.val x.property, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  choose c hcB using hext
  have hinj : Function.Injective c := by
    intro B₁ B₂ h
    ext m
    have h1 := hcB B₁ ⟨u m, hu_mem m⟩
    have h2 := hcB B₂ ⟨u m, hu_mem m⟩
    rw [hlam] at h1 h2
    rw [h, ← h2] at h1
    constructor <;> intro hm
    · by_contra hm'
      simp only [hm, hm', ↓reduceIte] at h1
      exact hk0 h1
    · by_contra hm'
      simp only [hm, hm', ↓reduceIte] at h1
      exact hk0 h1.symm
  have hcs : Countable (Set ℕ) := hinj.countable
  have h1 : Cardinal.mk (Set ℕ) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.mpr hcs
  have h2 : Cardinal.aleph0 < Cardinal.mk (Set ℕ) := by
    rw [Cardinal.mk_set, Cardinal.mk_nat]
    exact Cardinal.cantor _
  exact absurd h1 (not_le.mpr h2)

end Counting

/-- The additive subgroup `Σ_{|w| = k} R x_w + J^{k+1}` (words multiplied on the left). -/
def wordSpanLeft (J : Ideal R) (X : Finset R) (k : ℕ) : AddSubgroup R :=
  AddSubgroup.closure {z | ∃ w : List R, (∀ a ∈ w, a ∈ X) ∧ w.length = k ∧ ∃ r, z = r * w.prod} ⊔
    (J ^ (k + 1)).toAddSubgroup

variable {J : Ideal R} [J.IsTwoSided] {X : Finset R}

theorem mem_wordSpanLeft (hX : ∀ x ∈ X, x ∈ J)
    (hgen : ∀ y ∈ J, ∃ c : R → R, y - ∑ x ∈ X, c x * x ∈ J ^ 2) :
    ∀ k : ℕ, ∀ y ∈ J ^ (k + 1), y ∈ wordSpanLeft J X (k + 1) := by
  have hstep : ∀ (k : ℕ) (w : List R), (∀ a ∈ w, a ∈ X) → w.length = k → ∀ j ∈ J,
      j * w.prod ∈ wordSpanLeft J X (k + 1) := by
    intro k w hw hlen j hj
    obtain ⟨c, hc⟩ := hgen j hj
    have hsplit : j * w.prod = ∑ x ∈ X, c x * (x :: w).prod +
        (j - ∑ x ∈ X, c x * x) * w.prod := by
      simp only [List.prod_cons, sub_mul, Finset.sum_mul, mul_assoc]
      abel
    rw [hsplit]
    refine add_mem (AddSubgroup.mem_sup_left (sum_mem fun x hx => AddSubgroup.subset_closure
      ⟨x :: w, ?_, by simp [hlen], c x, rfl⟩)) (AddSubgroup.mem_sup_right ?_)
    · intro a ha
      rcases List.mem_cons.mp ha with h | h
      · rw [h]; exact hx
      · exact hw a h
    · change _ ∈ J ^ (k + 1 + 1)
      have hw' : w.prod ∈ J ^ k :=
        hlen ▸ Ideal.list_prod_mem_pow (l := w) fun a ha => hX a (hw a ha)
      rw [show k + 1 + 1 = 2 + k by ring, Ideal.IsTwoSided.pow_add]
      exact Submodule.mul_mem_mul hc hw'
  intro k
  induction k with
  | zero =>
    intro y hy
    rw [zero_add, Submodule.pow_one] at hy
    simpa using hstep 0 [] (by simp) rfl y hy
  | succ k ih =>
    intro y hy
    rw [show k + 1 + 1 = 1 + (k + 1) by ring, Ideal.IsTwoSided.pow_add, Submodule.pow_one] at hy
    refine Submodule.mul_induction_on hy (fun a ha b hb => ?_) (fun _ _ => add_mem)
    obtain ⟨g, hg, q, hq, rfl⟩ := AddSubgroup.mem_sup.mp (ih b hb)
    rw [mul_add]
    clear hb
    refine add_mem ?_ (AddSubgroup.mem_sup_right ?_)
    · induction hg using AddSubgroup.closure_induction with
      | mem z hz =>
        obtain ⟨w, hw, hlen, r, rfl⟩ := hz
        rw [← mul_assoc]
        exact hstep (k + 1) w hw hlen _ (Ideal.mul_mem_right r J ha)
      | zero => rw [mul_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
      | neg x _ hx => rw [mul_neg]; exact neg_mem hx
    · change a * q ∈ J ^ (k + 1 + 1 + 1)
      rw [show k + 1 + 1 + 1 = 1 + (k + 1 + 1) by ring, Ideal.IsTwoSided.pow_add,
        Submodule.pow_one]
      exact Submodule.mul_mem_mul ha hq

/-- **Nilpotence from `J = F + J²`, left generators.**  A left T-nilpotent two-sided ideal `J`
with `J ⊆ Σ_{x ∈ X} R x + J²` (`X ⊆ J` finite) is nilpotent. -/
theorem isNilpotent_of_fg_left (hX : ∀ x ∈ X, x ∈ J) (hT : IsLeftTNilpotent J)
    (hgen : ∀ y ∈ J, ∃ c : R → R, y - ∑ x ∈ X, c x * x ∈ J ^ 2) : IsNilpotent J := by
  obtain ⟨N, hN⟩ := exists_words_eq_zero hX hT
  have hN1 : ∀ w : List R, (∀ a ∈ w, a ∈ X) → w.length = N + 1 → w.prod = 0 := by
    intro w hw hlen
    rw [← List.take_append_drop N w, List.prod_append,
      hN _ (fun a ha => hw a (List.mem_of_mem_take ha)) (by simp [hlen]), zero_mul]
  have hle : J ^ (N + 1) ≤ J ^ (N + 1 + 1) := by
    intro y hy
    have hy' := mem_wordSpanLeft hX hgen N y hy
    have hcl : AddSubgroup.closure {z | ∃ w : List R, (∀ a ∈ w, a ∈ X) ∧ w.length = N + 1 ∧
        ∃ r, z = r * w.prod} = ⊥ := by
      rw [AddSubgroup.closure_eq_bot_iff]
      rintro z ⟨w, hw, hlen, r, rfl⟩
      rw [hN1 w hw hlen, mul_zero]; rfl
    rw [wordSpanLeft, hcl, bot_sup_eq] at hy'
    exact hy'
  refine ⟨N + 1, ?_⟩
  rw [Submodule.zero_eq_bot]
  by_contra hne
  have : Nontrivial ↥(J ^ (N + 1)) := Submodule.nontrivial_iff_ne_bot.mpr hne
  refine smul_top_ne_top_of_isLeftTNilpotent hT (M := ↥(J ^ (N + 1))) ?_
  refine eq_top_iff.mpr fun z _ => ?_
  have hz : (z : R) ∈ J * J ^ (N + 1) := by
    rw [← Ideal.IsTwoSided.pow_succ]; exact hle z.property
  have hmulle : J * J ^ (N + 1) ≤ J ^ (N + 1) :=
    Submodule.mul_le.mpr fun a _ b hb => Ideal.mul_mem_left _ a hb
  have key : ∀ y (hy : y ∈ J * J ^ (N + 1)) (hy' : y ∈ J ^ (N + 1)),
      (⟨y, hy'⟩ : ↥(J ^ (N + 1))) ∈ J • (⊤ : Submodule R ↥(J ^ (N + 1))) := by
    intro y hy
    induction hy using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      intro _
      exact Submodule.smul_mem_smul ha (Submodule.mem_top : (⟨b, hb⟩ : ↥(J ^ (N + 1))) ∈ ⊤)
    | add x hx y hy ihx ihy =>
      intro _
      exact add_mem (ihx (hmulle hx)) (ihy (hmulle hy))
  exact key _ hz z.property

/-- Left perfect ∧ left Kasch ∧ left simple-injective ∧ countable ⟹ semiprimary. -/
theorem P_20_of_P_107_left_of_P_82_left (h149 : P_149 R) (h107 : P_107.left R)
    (h82 : P_82.left R) (h81 : P_81.left R) : P_20 R := by
  classical
  have : Countable R := h149
  have h25 : P_25 R := T_106 (Or.inl h82)
  obtain ⟨X, hXJ, hXspan⟩ := exists_fg_of_countable h107 h25 h81
  have hnil : IsNilpotent (Ring.jacobson R) := by
    refine isNilpotent_of_fg_left hXJ (isLeftTNilpotent_iff_old.mpr h82.2) fun y hy => ?_
    obtain ⟨a, ha, q, hq, haq⟩ := Submodule.mem_sup.mp (hXspan hy)
    obtain ⟨g, -, hg⟩ := Submodule.mem_span_finset.mp ha
    refine ⟨g, ?_⟩
    have : ∑ x ∈ X, g x * x = a := by rw [← hg]; rfl
    rw [this, ← haq, add_sub_cancel_left]
    exact hq
  exact T_93.mpr ⟨hnil, h82.1⟩

end PerfectSICountable

end DartLean
