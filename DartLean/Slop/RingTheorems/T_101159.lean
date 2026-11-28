module

public import DartLean.Slop.Injectivity.FIInjectiveDisjointSup
public import DartLean.Slop.Divisibility.ACCPChain
public import DartLean.Slop.Injectivity.PInjective
public import DartLean.Slop.RingTheorems.T_160
public import DartLean.Slop.RingProperties.P_85.Def
public import DartLean.Slop.RingProperties.P_88.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101159` — right FI-injective ∧ left ACCP ⟹ finite right uniform dimension

**Proof** (written left-handed in
`FIUdim.p85_left`: left FI ∧ ACC on principal *right* ideals ⟹ finite left uniform dimension).
Suppose `R k₀ ⊕ R k₁ ⊕ ⋯` is direct (`kᵢ ≠ 0`); put `Fₙ = R k₀ + ⋯ + R kₙ` and
`Lₙ = ∑_{i > n} R kᵢ`.
1. *Nested complements*: `M₀ ⊇ L₀` maximal with `M₀ ∩ F₀ = 0`, and `Mₙ₊₁ ⊇ Lₙ₊₁` maximal among
   the left ideals inside `Mₙ` missing `R kₙ₊₁`.  A modular-lattice argument
   (`FIUdim.maximal_disjoint_sup`) shows `Mₙ₊₁` is maximal among *all* left ideals missing
   `Fₙ₊₁`.
2. *FI*: the projection `Mₙ ⊕ Fₙ → Fₙ` has f.g. image, so it is right multiplication by `xₙ`;
   then `l(xₙ) = Mₙ` by maximality.
3. *Chain*: `l(xₙ₊₁) = Mₙ₊₁ ⊆ Mₙ = l(xₙ)`, so P-injectivity (`T_160`) gives `xₙ ∈ xₙ₊₁ R`; and
   `xₙ₊₁ ∈ xₙ R` would give `kₙ₊₁ = kₙ₊₁ xₙ₊₁ ∈ kₙ₊₁ xₙ R = 0`.  So `x₀ R ⊊ x₁ R ⊊ ⋯`.

The ACC hypothesis is on the *opposite* side from FI.  FI cannot be weakened to P-injectivity,
even with simple-injectivity added (`3:95 ∧ 2:88 ⟹ 3:85` and `3:107 ∧ 3:95 ∧ 2:88 ⟹ 3:85` have
known counterexamples).  The rule contains right FI ∧ ACC on left annihilators ⟹ `I₀` (`FIIZero.p48_of_P_108_right`): under
right P-injectivity principal left ideals are left annihilators.

Citation: none.  The rule generalizes J. Clark, D. V. Huynh, *When is a self-injective semiperfect
ring quasi-Frobenius?*, J. Algebra 165 (1994) 531–542, Theorem 2 ((e) ⟹ (a): a right
self-injective ring with ACC on principal left or right ideals has `R ⧸ J` semisimple), but that
theorem assumes self-injectivity, which the rule lacks, so it is not cited.
-/

namespace FIUdim

/-- **Nested complements.**  In a modular lattice, let `A` be maximal disjoint from `F`,
`K ≤ A`, and `B` maximal among the elements of `Iic A` disjoint from `K`.  Then `B` is maximal
disjoint from `F ⊔ K`. -/
theorem maximal_disjoint_sup {α : Type*} [Lattice α] [IsModularLattice α] [OrderBot α]
    {A F K B : α} (hA : Maximal (fun N => Disjoint F N) A) (hKA : K ≤ A)
    (hB : Maximal (fun N => N ≤ A ∧ Disjoint K N) B) :
    Maximal (fun N => Disjoint (F ⊔ K) N) B := by
  have hFA : F ⊓ A = ⊥ := disjoint_iff.mp hA.1
  refine ⟨?_, fun N hN hBN => ?_⟩
  · have h1 : (K ⊔ F) ⊓ A = K := by rw [sup_inf_assoc_of_le F hKA, hFA, sup_bot_eq]
    change Disjoint (F ⊔ K) B
    rw [disjoint_iff, sup_comm]
    refine le_bot_iff.mp ?_
    calc (K ⊔ F) ⊓ B ≤ (K ⊔ F) ⊓ A ⊓ B := le_inf (inf_le_inf_left _ hB.1.1) inf_le_right
      _ = K ⊓ B := by rw [h1]
      _ = ⊥ := disjoint_iff.mp hB.1.2
  have hNKF : N ⊓ (K ⊔ F) = ⊥ := by rw [sup_comm, inf_comm]; exact disjoint_iff.mp hN
  have hNF : (F ⊔ N) ⊓ (K ⊔ F) = F := by
    rw [sup_inf_assoc_of_le N le_sup_right, hNKF, sup_bot_eq]
  have hP : Disjoint K (A ⊓ (F ⊔ N)) := by
    rw [disjoint_iff]
    refine le_bot_iff.mp ?_
    calc K ⊓ (A ⊓ (F ⊔ N)) ≤ F ⊓ A := le_inf
          (le_trans (le_inf (inf_le_left.trans le_sup_left) (inf_le_right.trans inf_le_right))
            (by rw [inf_comm, hNF]))
          (inf_le_right.trans inf_le_left)
      _ = ⊥ := hFA
  have hPB : A ⊓ (F ⊔ N) ≤ B :=
    hB.2 ⟨inf_le_left, hP⟩ (le_inf hB.1.1 (hBN.trans le_sup_right))
  have hAN : Disjoint F (A ⊔ N) := by
    have h2 : (N ⊔ A) ⊓ (N ⊔ F) ≤ N := by
      rw [sup_inf_assoc_of_le A le_sup_left, sup_comm N F]
      exact sup_le le_rfl (hPB.trans hBN)
    rw [disjoint_iff]
    refine le_bot_iff.mp ?_
    calc F ⊓ (A ⊔ N) ≤ (F ⊔ K) ⊓ N := le_inf (inf_le_left.trans le_sup_left)
          (le_trans (le_inf (by rw [sup_comm]; exact inf_le_right) (inf_le_left.trans le_sup_right))
            h2)
      _ = ⊥ := disjoint_iff.mp hN
  have hNA : N ≤ A := le_sup_right.trans (hA.2 hAN le_sup_left)
  exact hB.2 ⟨hNA, hN.mono_left le_sup_right⟩ hBN

variable {R : Type u} [Ring R]

/-- **Relative Zorn**: above `L ≤ A` with `L` disjoint from `K` sits a submodule maximal among
those inside `A` disjoint from `K`. -/
theorem exists_maximal_le_disjoint {M : Type*} [AddCommGroup M] [Module R M]
    {L A K : Submodule R M} (hLA : L ≤ A) (hKL : Disjoint K L) :
    ∃ B : Submodule R M, L ≤ B ∧ Maximal (fun N => N ≤ A ∧ Disjoint K N) B := by
  obtain ⟨c, hac, hmax⟩ :
      ∃ c, L ≤ c ∧ Maximal (· ∈ {c' : Submodule R M | c' ≤ A ∧ Disjoint K c'}) c := by
    refine zorn_le_nonempty₀ _ (fun ch hchsub hchain y hy => ?_) L ⟨hLA, hKL⟩
    refine ⟨sSup ch, ⟨sSup_le fun z hz => (hchsub hz).1, ?_⟩, fun z hz => le_sSup hz⟩
    rw [disjoint_iff_inf_le]
    rintro x ⟨hxb, hxS⟩
    obtain ⟨J, hJc, hxJ⟩ := (Submodule.mem_sSup_of_directed ⟨y, hy⟩ hchain.directedOn).1 hxS
    exact (hchsub hJc).2.le_bot ⟨hxb, hxJ⟩
  exact ⟨c, hac, hmax⟩

/-- **T_101159, left-handed**: left FI-injective ∧ ACC on principal right ideals ⟹
finite left uniform dimension. -/
theorem p85_left (hL : P_108.left R) (hacc : P_88.right R) : P_85.left R := by
  rintro ⟨f, hne, hind⟩
  have hk : ∀ n, ∃ k ∈ f n, k ≠ 0 := fun n => Submodule.exists_mem_ne_zero_of_ne_bot (hne n)
  choose k hkf hk0 using hk
  let K : ℕ → Ideal R := fun n => Ideal.span {k n}
  have hKind : iSupIndep K :=
    hind.mono fun n => (Ideal.span_singleton_le_iff_mem _).mpr (hkf n)
  let F : ℕ → Ideal R := fun n => Nat.rec (motive := fun _ => Ideal R) (K 0)
    (fun n Fn => Fn ⊔ K (n + 1)) n
  let L : ℕ → Ideal R := fun n => ⨆ i ∈ Set.Ioi n, K i
  have hFle : ∀ n, F n ≤ ⨆ i ∈ Set.Iic n, K i := by
    intro n
    induction n with
    | zero => exact le_biSup K (Set.mem_Iic.mpr le_rfl)
    | succ n ih =>
      refine sup_le (ih.trans (biSup_mono fun i hi => ?_)) (le_biSup K (Set.mem_Iic.mpr le_rfl))
      exact Set.mem_Iic.mpr ((Set.mem_Iic.mp hi).trans (Nat.le_succ n))
  have hFL : ∀ n, Disjoint (F n) (L n) := fun n =>
    (hKind.disjoint_biSup_biSup (Set.Iic_disjoint_Ioi le_rfl)).mono_left (hFle n)
  have hFfg : ∀ n, (F n).FG := by
    intro n
    induction n with
    | zero => exact Submodule.fg_span_singleton (k 0)
    | succ n ih => exact Submodule.FG.sup ih (Submodule.fg_span_singleton _)
  have hKL : ∀ n, K (n + 1) ≤ L n := fun n =>
    le_biSup K (Set.mem_Ioi.mpr (Nat.lt_succ_self n))
  have hLL : ∀ n, L (n + 1) ≤ L n := fun n =>
    biSup_mono fun i hi => Set.mem_Ioi.mpr ((Nat.lt_succ_self n).trans (Set.mem_Ioi.mp hi))
  have hKLd : ∀ n, Disjoint (K (n + 1)) (L (n + 1)) := fun n =>
    hKind.disjoint_biSup (lt_irrefl (n + 1))
  let P : ℕ → Ideal R → Prop := fun n A => L n ≤ A ∧ Maximal (fun N => Disjoint (F n) N) A
  have h0 : ∃ A, P 0 A := by
    obtain ⟨A, hLA, hA⟩ := exists_maximal_disjoint_of_le (hFL 0)
    exact ⟨A, hLA, hA⟩
  have hstep : ∀ n (A : {A // P n A}), ∃ B : {B // P (n + 1) B}, B.val ≤ A.val := by
    rintro n ⟨A, hLA, hA⟩
    obtain ⟨B, hLB, hB⟩ := exists_maximal_le_disjoint ((hLL n).trans hLA) (hKLd n)
    exact ⟨⟨B, hLB, maximal_disjoint_sup hA ((hKL n).trans hLA) hB⟩, hB.1.1⟩
  choose g hg using hstep
  let M : ∀ n, {A // P n A} := fun n =>
    Nat.rec (motive := fun n => {A // P n A}) ⟨h0.choose, h0.choose_spec⟩ (fun n A => g n A) n
  have hMle : ∀ n, (M (n + 1)).val ≤ (M n).val := fun n => hg n (M n)
  have hx : ∀ n, ∃ x : R, (∀ m ∈ (M n).val, m * x = 0) ∧ ∀ y ∈ F n, y * x = y := fun n =>
    FIInjective.exists_mul_of_disjoint hL (M n).property.2.1.symm (hFfg n)
  choose x hxM hxF using hx
  have hann : ∀ n y, y * x n = 0 → y ∈ (M n).val := by
    intro n y hy
    have hdisj : Disjoint (F n) (leftAnnihilator {x n}) := by
      rw [Submodule.disjoint_def]
      intro z hzF hz
      rw [← hxF n z hzF]
      exact mem_leftAnnihilator_singleton.mp hz
    have hle : (M n).val ≤ leftAnnihilator {x n} := fun m hm =>
      mem_leftAnnihilator_singleton.mpr (hxM n m hm)
    exact (M n).property.2.2 hdisj hle (mem_leftAnnihilator_singleton.mpr hy)
  have hdiv : ∀ n, ∃ c, x n = x (n + 1) * c := fun n =>
    (P_95_iff R).mp (T_160 hL) (x (n + 1)) (x n) fun y hy =>
      hxM n y (hMle n (hann (n + 1) y hy))
  refine not_wellFoundedGT_isPrincipal_of_span_chain (fun n => MulOpposite.op (x n))
    (fun n => ?_) (fun n => ?_) hacc
  · obtain ⟨c, hc⟩ := hdiv n
    exact Ideal.mem_span_singleton'.mpr ⟨MulOpposite.op c, by rw [hc, MulOpposite.op_mul]⟩
  · intro hmem
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hmem
    have hr' : x (n + 1) = x n * r.unop := by
      apply MulOpposite.op_injective
      rw [MulOpposite.op_mul, MulOpposite.op_unop, hr]
    apply hk0 (n + 1)
    have hkF : k (n + 1) ∈ F (n + 1) := Submodule.mem_sup_right (Ideal.mem_span_singleton_self _)
    have hkM : k (n + 1) ∈ (M n).val := (M n).property.1 (hKL n (Ideal.mem_span_singleton_self _))
    rw [← hxF (n + 1) _ hkF, hr', ← mul_assoc, hxM n _ hkM, zero_mul]

end FIUdim

variable {R : Type u} [Ring R]

/-- **T_101159** (DaRT sides `3:108 ∧ 2:88 ⟹ 3:85`): *a right FI-injective ring with ACC on
principal left ideals has finite right uniform dimension.* -/
@[dart_ring_theorem]
theorem T_101159 : P_108.right R ∧ P_88.left R → P_85.right R := fun ⟨hR, h88⟩ =>
  FIUdim.p85_left (R := Rᵐᵒᵖ) hR (RingProperty.right_op_of_left R h88)

/-- The mirror of **T_101159**: *left FI-injective ∧ ACC on principal right ideals ⟹ finite left
uniform dimension.* -/
theorem T_101159_mirror : P_108.left R ∧ P_88.right R → P_85.left R := fun ⟨hL, h88⟩ =>
  FIUdim.p85_left hL h88

end DartLean
