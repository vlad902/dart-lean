module

public import DartLean.Slop.Distributive.DistributiveRightGoldieOre
public import DartLean.Slop.Distributive.DistributiveFiniteBimodule

@[expose] public section

universe u

namespace DartLean

/-! # Finite layers in right distributive left Goldie rings (input F4 of `T_101327`)

Let `R` be right distributive with finite left uniform dimension and ACC on left annihilators,
`F` a finite family of pairwise incomparable completely prime ideals with nilpotent intersection
`N`, and `pw F i` the left ideal spanned by `i`-fold products from `N`.  The main result is
`wellFoundedLT_layer`: for `i ≥ 1` the `S`-divisible left ideals between `pwⁱ⁺¹` and `pwⁱ`
(`S = R ∖ ⋃ F`) satisfy DCC.  The proof takes three elementary steps.

* **Part 1, Hom bound** (`finrank_le_of_stephenson`).  Let `S` be a left distributive ring acting
  `D`-linearly on a finite-dimensional `D`-space `V`.  A subspace `L ≤ V^ι` (`ι` finite) whose
  coordinates are pairwise linked by Stephenson relations `φ α ℓᵢ = φ c ℓⱼ`,
  `φ (1 - α) ℓⱼ = φ d ℓᵢ` has `dim L ≤ dim V`.  Along a composition series by stable subspaces,
  each simple factor has a maximal left ideal `M` acting injectively outside it
  (`DistributiveUniformDim.exists_maximal_torsionFree`).  Since `α ∉ M` or `1 - α ∉ M`, the
  coordinates are totally preordered, and the top one embeds the factor of `L`.
* **Part 3, total kernel** (`nd`, `mem_pw_succ_of_mul_eq_zero`).  Fix a separating central
  idempotent `e` of `Q ∈ F` and let `h` be least with `e pwʰ = 0`.  An `x` in `e pwⁱ` with
  `x · pw^{h-1-i} = 0` lies in `pwⁱ⁺¹`.  The step uses Stephenson for a pair `x', x` and
  saturation by the good elements `β e + (1 - e)`.
* **Part 4** (`exists_vectorSpace_left`).  `T = e pw^{h-1}` is a finite-dimensional vector space
  over the left quotient division ring of `R / Q`, and right multiplication on it is linear.
* **Part 5, assembly** (`exists_measure`, `wellFoundedLT_layer`).  A finite `Y ⊆ pw^{h-1-i}` of
  maximal image dimension in `T^Y` makes `x ↦ (x y)_{y ∈ Y}` detect `pwⁱ⁺¹`.  The image
  dimensions of the `e`-components, summed over `F`, strictly increase along strict inclusions
  of divisible layer ideals.
-/

namespace DistributiveLayerDim

open Module

section HomBound

variable {S : Type u} [Ring S] {D : Type*} [DivisionRing D] {V : Type*} [AddCommGroup V]
  [Module D V] {φ : S →+* Module.End D V}

/-- Rank–nullity for a submodule: `dim L = dim π(L) + dim (L ∩ ker π)`. -/
theorem finrank_eq_map_add_inf_ker {Z W : Type*} [AddCommGroup Z] [Module D Z]
    [AddCommGroup W] [Module D W] [FiniteDimensional D Z] (L : Submodule D Z) (π : Z →ₗ[D] W) :
    finrank D L = finrank D (L.map π) + finrank D ↥(L ⊓ LinearMap.ker π) := by
  rw [← (π.domRestrict L).finrank_range_add_finrank_ker, LinearMap.range_domRestrict,
    LinearMap.ker_domRestrict]
  have hle : L ⊓ LinearMap.ker π ≤ L := inf_le_left
  have : (LinearMap.ker π).comap L.subtype = (L ⊓ LinearMap.ker π).comap L.subtype := by
    ext x
    simp
  rw [this, (Submodule.comapSubtypeEquivOfLe hle).finrank_eq]

/-- A total preorder on a finite nonempty type has a top element. -/
theorem exists_top {ι : Type*} [Finite ι] [Nonempty ι] (pre : ι → ι → Prop)
    (htot : ∀ i j, pre i j ∨ pre j i) (htrans : ∀ i j k, pre i j → pre j k → pre i k) :
    ∃ m, ∀ i, pre i m := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, s.Nonempty → ∃ m, ∀ i ∈ s, pre i m := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro h; simp at h
    | insert a s _ ih =>
      intro _
      rcases s.eq_empty_or_nonempty with rfl | hs
      · refine ⟨a, fun i hi => ?_⟩
        have : i = a := by simpa using hi
        subst this
        rcases htot i i with h | h <;> exact h
      · obtain ⟨m, hm⟩ := ih hs
        rcases htot m a with h | h
        · exact ⟨a, fun i hi => by
            rcases Finset.mem_insert.mp hi with rfl | hi
            · rcases htot i i with h' | h' <;> exact h'
            · exact htrans _ _ _ (hm i hi) h⟩
        · exact ⟨m, fun i hi => by
            rcases Finset.mem_insert.mp hi with rfl | hi
            · exact h
            · exact hm i hi⟩
  obtain ⟨m, hm⟩ := key Finset.univ Finset.univ_nonempty
  exact ⟨m, fun i => hm i (Finset.mem_univ i)⟩

variable (hd : P_104.left S)
include hd

theorem finrank_le_aux [FiniteDimensional D V] {ι : Type*} [Finite ι] (L : Submodule D (ι → V))
    (hL : ∀ i j : ι, ∃ α c d : S, ∀ ℓ ∈ L, φ α (ℓ i) = φ c (ℓ j) ∧ φ (1 - α) (ℓ j) = φ d (ℓ i))
    (n : ℕ) :
    ∀ U W : Submodule D V, DistributiveUniformDim.IsStable φ U →
      DistributiveUniformDim.IsStable φ W → U ≤ W → finrank D W - finrank D U = n →
      finrank D ↥(L ⊓ Submodule.pi Set.univ (fun _ => W)) ≤
        finrank D ↥(L ⊓ Submodule.pi Set.univ (fun _ => U)) + (finrank D W - finrank D U) := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro U W hU hW hUW hn
  rcases eq_or_lt_of_le hUW with rfl | hlt
  · simp
  let Sx : Set (Submodule D V) := {X | DistributiveUniformDim.IsStable φ X ∧ U < X ∧ X ≤ W}
  obtain ⟨X, ⟨hXs, hUX, hXW⟩, hXmin⟩ :=
    (measure fun X : Submodule D V => finrank D X).wf.has_min Sx ⟨W, hW, hlt, le_rfl⟩
  have hcov : ∀ Y : Submodule D V, DistributiveUniformDim.IsStable φ Y → U ≤ Y → Y ≤ X →
      Y = U ∨ Y = X := by
    intro Y hY hUY hYX
    rcases eq_or_lt_of_le hUY with h | h
    · exact Or.inl h.symm
    · rcases eq_or_lt_of_le hYX with h' | h'
      · exact Or.inr h'
      · exact absurd (Submodule.finrank_lt_finrank_of_lt h')
          (hXmin Y ⟨hY, h, h'.le.trans hXW⟩)
  have hrk1 := Submodule.finrank_lt_finrank_of_lt hUX
  have hrk2 := Submodule.finrank_mono hXW
  have hIH := ih (finrank D W - finrank D X) (by omega) X W hXs hW hXW rfl
  -- the step `U < X`
  let LU := L ⊓ Submodule.pi Set.univ (fun _ : ι => U)
  let LX := L ⊓ Submodule.pi Set.univ (fun _ : ι => X)
  suffices hstep : finrank D LX ≤ finrank D LU + (finrank D X - finrank D U) by
    have hIH' : finrank D ↥(L ⊓ Submodule.pi Set.univ (fun _ => W)) ≤
        finrank D LX + (finrank D W - finrank D X) := hIH
    change finrank D ↥(L ⊓ Submodule.pi Set.univ (fun _ => W)) ≤ finrank D LU + _
    omega
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : LX = ⊥ := by
      refine eq_bot_iff.mpr fun ℓ _ => ?_
      rw [Submodule.mem_bot]
      exact funext fun i => hι.elim i
    rw [this, finrank_bot]
    exact Nat.zero_le _
  obtain ⟨M, hM, hMt⟩ := DistributiveUniformDim.exists_maximal_torsionFree hd hU hXs hUX hcov
  -- `pre i j`: the `j`-th coordinate in `U` forces the `i`-th one in `U`
  let pre : ι → ι → Prop := fun i j => ∀ ℓ ∈ LX, ℓ j ∈ U → ℓ i ∈ U
  have htot : ∀ i j, pre i j ∨ pre j i := by
    intro i j
    obtain ⟨α, c, d, hαcd⟩ := hL i j
    by_cases hα : α ∈ M
    · have h1α : 1 - α ∉ M := fun h => hM.ne_top ((Ideal.eq_top_iff_one M).mpr (by
        simpa using M.add_mem hα h))
      refine Or.inr fun ℓ hℓ hℓi => hMt (1 - α) h1α _ (hℓ.2 j (Set.mem_univ _)) ?_
      rw [(hαcd ℓ hℓ.1).2]
      exact hU d _ hℓi
    · refine Or.inl fun ℓ hℓ hℓj => hMt α hα _ (hℓ.2 i (Set.mem_univ _)) ?_
      rw [(hαcd ℓ hℓ.1).1]
      exact hU c _ hℓj
  obtain ⟨m, hm⟩ := exists_top pre htot fun i j k hij hjk ℓ hℓ h => hij ℓ hℓ (hjk ℓ hℓ h)
  let π : (ι → V) →ₗ[D] V := LinearMap.proj m
  have hker : LX ⊓ LinearMap.ker π = LU ⊓ LinearMap.ker π := by
    refine le_antisymm (fun ℓ hℓ => ⟨⟨hℓ.1.1, fun i _ => hm i ℓ hℓ.1 ?_⟩, hℓ.2⟩)
      (inf_le_inf_right _ (inf_le_inf_left _ (Submodule.pi_mono fun _ _ => hUX.le)))
    rw [show ℓ m = π ℓ from rfl, LinearMap.mem_ker.mp hℓ.2]
    exact U.zero_mem
  have hmapinf : LX.map π ⊓ U = LU.map π := by
    refine le_antisymm ?_ fun v hv => ?_
    · rintro v ⟨⟨ℓ, hℓ, rfl⟩, hv⟩
      exact ⟨ℓ, ⟨hℓ.1, fun i _ => hm i ℓ hℓ hv⟩, rfl⟩
    · obtain ⟨ℓ, hℓ, rfl⟩ := hv
      exact ⟨⟨ℓ, ⟨hℓ.1, fun i _ => hUX.le (hℓ.2 i (Set.mem_univ _))⟩, rfl⟩,
        hℓ.2 m (Set.mem_univ _)⟩
  have hmapX : LX.map π ⊔ U ≤ X := sup_le (by
    rintro _ ⟨ℓ, hℓ, rfl⟩
    exact hℓ.2 m (Set.mem_univ _)) hUX.le
  have h1 := finrank_eq_map_add_inf_ker LX π
  have h2 := finrank_eq_map_add_inf_ker LU π
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (LX.map π) U
  have h4 := Submodule.finrank_mono hmapX
  rw [hmapinf] at h3
  rw [hker] at h1
  omega

/-- **The Hom bound.**  A subspace of `V^ι` whose coordinates are pairwise linked by Stephenson
relations has dimension at most `dim V`. -/
theorem finrank_le_of_stephenson [FiniteDimensional D V] {ι : Type*} [Finite ι]
    (L : Submodule D (ι → V))
    (hL : ∀ i j : ι, ∃ α c d : S, ∀ ℓ ∈ L, φ α (ℓ i) = φ c (ℓ j) ∧ φ (1 - α) (ℓ j) = φ d (ℓ i)) :
    finrank D L ≤ finrank D V := by
  have h := finrank_le_aux hd L hL _ ⊥ ⊤
    (fun y x hx => by rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero])
    (fun _ _ _ => Submodule.mem_top) bot_le rfl
  have hbot : L ⊓ Submodule.pi Set.univ (fun _ => (⊥ : Submodule D V)) = ⊥ := by
    refine eq_bot_iff.mpr fun ℓ hℓ => ?_
    rw [Submodule.mem_bot]
    exact funext fun i => (Submodule.mem_bot D).mp (hℓ.2 i (Set.mem_univ _))
  have htop : L ⊓ Submodule.pi Set.univ (fun _ => (⊤ : Submodule D V)) = L := by
    refine inf_eq_left.mpr fun ℓ _ i _ => Submodule.mem_top
  rw [hbot, htop, finrank_bot, finrank_bot, finrank_top] at h
  omega

end HomBound

/-! ## Part 2: the filtration `pw F` and the components cut out by a central idempotent -/

section Pw

open DistributiveUniformDim (IsCP)
open DistributiveRightGoldie (NN Good pw)

variable {R : Type u} [Ring R] {F : Finset (Set R)}

theorem pw_zero : pw F 0 = ⊤ :=
  eq_top_iff.mpr fun x _ => by
    simpa using (pw F 0).mul_mem_left x
      (DistributiveRightGoldie.mem_pw_of_list (F := F) (l := []) rfl (by simp))

/-- The `n`-fold products, as left ideal generators. -/
theorem pw_induction {n : ℕ} {p : R → Prop} (h0 : p 0) (hadd : ∀ x y, p x → p y → p (x + y))
    (hgen : ∀ (r : R) (l : List R), l.length = n → (∀ x ∈ l, x ∈ NN F) → p (r * l.prod))
    {x : R} (hx : x ∈ pw F n) : p x := by
  suffices ∀ r : R, p (r * x) by simpa using this 1
  refine Submodule.span_induction (p := fun x _ => ∀ r : R, p (r * x)) ?_ (fun r => by simpa using h0)
    (fun x y _ _ hx hy r => by rw [mul_add]; exact hadd _ _ (hx r) (hy r))
    (fun s x _ hx r => by rw [smul_eq_mul, ← mul_assoc]; exact hx _) hx
  rintro _ ⟨l, hl, hlN, rfl⟩ r
  exact hgen r l hl hlN

variable (hF : ∀ Q ∈ F, IsCP Q)
include hF

theorem NN_mul_right {x : R} (hx : x ∈ NN F) (r : R) : x * r ∈ NN F :=
  fun Q hQ => (hF Q hQ).mul_right r (hx Q hQ)

theorem NN_mul_left (r : R) {x : R} (hx : x ∈ NN F) : r * x ∈ NN F :=
  fun Q hQ => (hF Q hQ).mul_left r (hx Q hQ)

/-- `pw F n` is a right ideal. -/
theorem pw_mul_right {n : ℕ} {x : R} (hx : x ∈ pw F n) (r : R) : x * r ∈ pw F n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pw_zero]; exact Submodule.mem_top
  have key : ∀ l : List R, l ≠ [] → (∀ x ∈ l, x ∈ NN F) →
      ∃ l' : List R, l'.length = l.length ∧ (∀ x ∈ l', x ∈ NN F) ∧ l'.prod = l.prod * r := by
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons a l ih =>
      intro _ hl
      rcases eq_or_ne l [] with rfl | hne
      · exact ⟨[a * r], rfl, by simpa using NN_mul_right hF (hl a (by simp)) r, by simp⟩
      · obtain ⟨l', hl'len, hl'N, hl'prod⟩ := ih hne fun x hx => hl x (List.mem_cons_of_mem _ hx)
        refine ⟨a :: l', by simp [hl'len], fun x hx => ?_, by simp [hl'prod, mul_assoc]⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hl x (by simp)
        · exact hl'N x hx
  refine pw_induction (p := fun x => x * r ∈ pw F n) (by simp) (fun x y hx hy => by
    rw [add_mul]; exact (pw F n).add_mem hx hy) (fun s l hl hlN => ?_) hx
  obtain ⟨l', hl'len, hl'N, hl'prod⟩ := key l (by rintro rfl; simp at hl; omega) hlN
  rw [mul_assoc, ← hl'prod]
  exact (pw F n).mul_mem_left s (DistributiveRightGoldie.mem_pw_of_list (hl'len.trans hl) hl'N)

/-- `pwⁱ · pwʲ ⊆ pwⁱ⁺ʲ`. -/
theorem mul_mem_pw_add {i j : ℕ} {x y : R} (hx : x ∈ pw F i) (hy : y ∈ pw F j) :
    x * y ∈ pw F (i + j) := by
  suffices ∀ x ∈ pw F i, x * y ∈ pw F (i + j) from this x hx
  refine pw_induction (p := fun y => ∀ x ∈ pw F i, x * y ∈ pw F (i + j)) (by simp)
    (fun y y' hy hy' x hx => by rw [mul_add]; exact (pw F _).add_mem (hy x hx) (hy' x hx))
    (fun s l hl hlN x hx => ?_) hy
  rw [← mul_assoc]
  refine pw_induction (p := fun z => z * l.prod ∈ pw F (i + j)) (by simp)
    (fun z z' hz hz' => by rw [add_mul]; exact (pw F _).add_mem hz hz')
    (fun r l' hl' hl'N => ?_) (pw_mul_right hF hx s)
  rw [mul_assoc, ← List.prod_append]
  exact (pw F _).mul_mem_left r (DistributiveRightGoldie.mem_pw_of_list
    (by simp [hl, hl']) fun z hz => by
      rcases List.mem_append.mp hz with hz | hz
      · exact hl'N z hz
      · exact hlN z hz)

theorem mul_mem_pw_succ {i : ℕ} {x n : R} (hx : x ∈ pw F i) (hn : n ∈ NN F) :
    x * n ∈ pw F (i + 1) :=
  mul_mem_pw_add hF hx (DistributiveRightGoldie.NN_subset_pw_one hn)

theorem mul_mem_pw_succ' {j : ℕ} {n y : R} (hn : n ∈ NN F) (hy : y ∈ pw F j) :
    n * y ∈ pw F (j + 1) := by
  rw [add_comm]
  exact mul_mem_pw_add hF (DistributiveRightGoldie.NN_subset_pw_one hn) hy

/-! ### A central idempotent separating `Q` -/

/-- The data of `DistributiveRightGoldieOre.exists_central_sep`. -/
structure IsSep (Q : Set R) (e : R) : Prop where
  idem : IsIdempotentElem e
  central : ∀ z, e * z = z * e
  not_mem : e ∉ Q
  one_sub_mem : 1 - e ∈ Q
  mem_other : ∀ Q' ∈ F, Q' ≠ Q → e ∈ Q'

variable {Q : Set R} (hQ : Q ∈ F) {e : R} (he : IsSep (F := F) Q e)
include hQ he

theorem mul_e_mem_NN {q : R} (hq : q ∈ Q) : q * e ∈ NN F := by
  intro Q' hQ'
  by_cases h : Q' = Q
  · subst h; exact (hF Q' hQ').mul_right _ hq
  · exact (hF Q' hQ').mul_left _ (he.mem_other Q' hQ' h)

/-- `a e + (1 - e)` is good for `a ∉ Q`. -/
theorem good_of_not_mem {a : R} (haQ : a ∉ Q) : a * e + (1 - e) ∈ Good F := by
  intro Q' hQ' hcQ'
  by_cases h : Q' = Q
  · subst h
    have hae : a * e ∈ Q' := by
      have := (hF Q' hQ').add_mem hcQ' ((hF Q' hQ').mul_left (-1) he.one_sub_mem)
      rwa [show a * e + (1 - e) + -1 * (1 - e) = a * e by noncomm_ring] at this
    rcases (hF Q' hQ').mem_or_mem hae with h | h
    · exact haQ h
    · exact he.not_mem h
  · have hae : a * e ∈ Q' := (hF Q' hQ').mul_left _ (he.mem_other Q' hQ' h)
    have h1 : 1 - e ∈ Q' := by
      have := (hF Q' hQ').add_mem hcQ' ((hF Q' hQ').mul_left (-1) hae)
      rwa [show a * e + (1 - e) + -1 * (a * e) = 1 - e by noncomm_ring] at this
    have := (hF Q' hQ').add_mem h1 (he.mem_other Q' hQ' h)
    rw [sub_add_cancel] at this
    exact (hF Q' hQ').one_not_mem this

omit hF hQ he in
theorem good_mul_eq {a x : R} (hx : e * x = x) : (a * e + (1 - e)) * x = a * x := by
  calc (a * e + (1 - e)) * x = a * (e * x) + (x - e * x) := by noncomm_ring
    _ = a * x := by rw [hx, sub_self, add_zero]

omit hF hQ in
theorem mul_good_eq {a x : R} (hx : e * x = x) : x * (a * e + (1 - e)) = x * a := by
  have hxe : x * e = x := by rw [← he.central, hx]
  calc x * (a * e + (1 - e)) = x * a * e + (x - x * e) := by noncomm_ring
    _ = x * a := by rw [mul_assoc, ← he.central a, ← mul_assoc, hxe, sub_self, add_zero]

/-- For `x` in the `e`-component of `pwⁱ` and `q ∈ Q`: `q x, x q ∈ pwⁱ⁺¹`. -/
theorem mul_mem_pw_succ_of_mem {i : ℕ} {x q : R} (hx : x ∈ pw F i) (hex : e * x = x)
    (hq : q ∈ Q) : x * q ∈ pw F (i + 1) := by
  have : x * q = x * (q * e) := by
    rw [← he.central q, ← mul_assoc, ← he.central x, hex]
  rw [this]
  exact mul_mem_pw_succ hF hx (mul_e_mem_NN hF hQ he hq)

theorem mul_mem_pw_succ_of_mem' {i : ℕ} {x q : R} (hx : x ∈ pw F i) (hex : e * x = x)
    (hq : q ∈ Q) : q * x ∈ pw F (i + 1) := by
  have : q * x = (q * e) * x := by rw [mul_assoc, hex]
  rw [this, add_comm]
  exact mul_mem_pw_add hF (DistributiveRightGoldie.NN_subset_pw_one
    (mul_e_mem_NN hF hQ he hq)) hx

end Pw

/-! ## Part 3: nondegeneracy of the multiplication pairing -/

section Pairing

open DistributiveUniformDim (IsCP)
open DistributiveRightGoldie (NN Good pw)

variable {R : Type u} [Ring R] {F : Finset (Set R)} (hF : ∀ Q ∈ F, IsCP Q)
  {K : ℕ} (hK : ∀ l : List R, l.length = K → (∀ x ∈ l, x ∈ NN F) → l.prod = 0)
  (hd : P_104.right R)
include hF hK hd

/-- Division by a good element inside the filtration. -/
theorem mem_pw_of_good_mul (h89 : P_89.left R) {c : R} (hc : c ∈ Good F) {m : ℕ} {z : R}
    (hcz : c * z ∈ pw F (m + 1)) : z ∈ pw F (m + 1) := by
  obtain ⟨z', hz', hcz'⟩ := DistributiveRightGoldie.exists_mul_eq_of_mem_pw hF hK hd
    (by omega) hc hcz
  have : z - z' = 0 := DistributiveRightGoldie.eq_zero_of_mul_eq_zero hF hK hd h89 hc
    (by rw [mul_sub, hcz', sub_self])
  rw [sub_eq_zero] at this
  exact this ▸ hz'

variable {Q : Set R} (hQ : Q ∈ F) {e : R} (he : IsSep (F := F) Q e)
include hQ he

/-- Right saturation: `x' t N ⊆ J` with `t ∉ Q` gives `x' N ⊆ J`. -/
theorem sat_right {x' t : R} (hex' : e * x' = x') (ht : t ∉ Q) {J : Set R}
    (h : ∀ n ∈ NN F, x' * t * n ∈ J) : ∀ n ∈ NN F, x' * n ∈ J := by
  intro n hn
  obtain ⟨z, hz, hzn⟩ := DistributiveRightGoldie.exists_mul_eq_of_mem_NN hF hK hd
    (good_of_not_mem hF hQ he ht) hn
  rw [← hzn, ← mul_assoc, mul_good_eq he hex']
  exact h z hz

/-- **Nondegeneracy step.**  If some `x` of the `e`-component of `pwⁱ ∖ pwⁱ⁺¹` has
`x N ⊆ pwⁱ⁺²`, then so does every `x'` of the `e`-component of `pwⁱ` (Stephenson for `x', x`:
`x' β = x c`, `x (1 - β) = x' d`; if `β ∉ Q` or `d ∉ Q` saturate, else `x ∈ pwⁱ⁺¹`). -/
theorem nd {i : ℕ} {x x' : R} (hx : x ∈ pw F i) (hex : e * x = x) (hx' : x' ∈ pw F i)
    (hex' : e * x' = x') (hZ : ∀ n ∈ NN F, x * n ∈ pw F (i + 2)) (hx1 : x ∉ pw F (i + 1)) :
    ∀ n ∈ NN F, x' * n ∈ pw F (i + 2) := by
  obtain ⟨β, c₂, d₂, h1, h2⟩ := PIRDistributive.exists_stephenson_right hd x' x
  have hZr : ∀ r, ∀ n ∈ NN F, x * r * n ∈ pw F (i + 2) := fun r n hn => by
    rw [mul_assoc]; exact hZ _ (NN_mul_left hF r hn)
  by_cases hβ : β ∈ Q
  · by_cases hd2 : d₂ ∈ Q
    · exfalso
      apply hx1
      have hsplit : x = x * β + x' * d₂ := by rw [← h2]; noncomm_ring
      rw [hsplit]
      exact (pw F _).add_mem (mul_mem_pw_succ_of_mem hF hQ he hx hex hβ)
        (mul_mem_pw_succ_of_mem hF hQ he hx' hex' hd2)
    · exact sat_right hF hK hd hQ he hex' hd2 fun n hn => by rw [← h2]; exact hZr _ n hn
  · exact sat_right hF hK hd hQ he hex' hβ fun n hn => by rw [h1]; exact hZr _ n hn

omit hK hd hQ in
/-- If `e pwᵐ ⊆ pwᵐ⁺¹` then `e pwᵐ = 0`. -/
theorem eq_zero_of_stuck (hK : ∀ l : List R, l.length = K → (∀ x ∈ l, x ∈ NN F) → l.prod = 0)
    {m : ℕ} (hm : ∀ z ∈ pw F m, e * z ∈ pw F (m + 1)) : ∀ z ∈ pw F m, e * z = 0 := by
  -- the inclusion propagates down the filtration
  have hprop : ∀ k, ∀ z ∈ pw F (m + k), e * z ∈ pw F (m + k + 1) := by
    intro k
    induction k with
    | zero => simpa using hm
    | succ k ih =>
      intro z hz
      refine pw_induction (p := fun z => e * z ∈ pw F (m + (k + 1) + 1)) (by simp)
        (fun a b ha hb => by rw [mul_add]; exact (pw F _).add_mem ha hb) ?_ hz
      intro r l hl hlN
      obtain ⟨l', a, rfl⟩ : ∃ l' a, l = l' ++ [a] := by
        rcases List.eq_nil_or_concat l with rfl | ⟨l', a, rfl⟩
        · simp at hl
        · exact ⟨l', a, by simp⟩
      have hl' : l'.length = m + k := by simp at hl; omega
      have h1 : e * (r * l'.prod) ∈ pw F (m + k + 1) :=
        ih _ ((pw F _).mul_mem_left r (DistributiveRightGoldie.mem_pw_of_list hl'
          fun x hx => hlN x (List.mem_append_left _ hx)))
      rw [List.prod_append, List.prod_singleton, ← mul_assoc, ← mul_assoc,
        show m + (k + 1) + 1 = m + k + 1 + 1 by omega]
      rw [← mul_assoc] at h1
      exact mul_mem_pw_succ hF h1 (hlN a (by simp))
  have hall : ∀ k, ∀ z ∈ pw F m, e * z ∈ pw F (m + k) := by
    intro k
    induction k with
    | zero => intro z hz; exact (pw F m).mul_mem_left e hz
    | succ k ih =>
      intro z hz
      have := hprop k _ (ih z hz)
      rwa [← mul_assoc, he.idem.eq] at this
  intro z hz
  have := hall K z hz
  rw [show m + K = K + m by omega] at this
  have hle := DistributiveRightGoldie.pw_antitone (F := F) (Nat.le_add_right K m) this
  rw [DistributiveRightGoldie.pw_eq_bot hK, Submodule.mem_bot] at hle
  exact hle

/-- **Total kernel.**  Let `h` be least with `e pwʰ = 0`.  For `i < h`, an `x` of the
`e`-component of `pwⁱ` with `x · pw^{h-1-i} = 0` lies in `pwⁱ⁺¹`. -/
theorem mem_pw_succ_of_mul_eq_zero {h : ℕ}
    (hmin : ∀ m < h, ¬ ∀ z ∈ pw F m, e * z = 0) :
    ∀ k i, i + 1 + k = h → ∀ x ∈ pw F i, e * x = x → (∀ y ∈ pw F k, x * y = 0) →
      x ∈ pw F (i + 1) := by
  intro k
  induction k with
  | zero =>
    intro i _ x _ _ hxy
    have := hxy 1 (by rw [pw_zero]; exact Submodule.mem_top)
    rw [mul_one] at this
    rw [this]; exact (pw F _).zero_mem
  | succ k ih =>
    intro i hik x hx hex hxy
    have hZ : ∀ n ∈ NN F, x * n ∈ pw F (i + 2) := by
      intro n hn
      refine ih (i + 1) (by omega) _ (mul_mem_pw_succ hF hx hn) ?_ fun y hy => ?_
      · rw [← mul_assoc, hex]
      · rw [mul_assoc]
        exact hxy _ (mul_mem_pw_succ' hF hn hy)
    by_contra hx1
    refine hmin (i + 1) (by omega) (eq_zero_of_stuck hF he hK fun z hz => ?_)
    refine pw_induction (p := fun z => e * z ∈ pw F (i + 1 + 1)) (by simp)
      (fun a b ha hb => by rw [mul_add]; exact (pw F _).add_mem ha hb) ?_ hz
    intro r l hl hlN
    obtain ⟨l', a, rfl⟩ : ∃ l' a, l = l' ++ [a] := by
      rcases List.eq_nil_or_concat l with rfl | ⟨l', a, rfl⟩
      · simp at hl
      · exact ⟨l', a, by simp⟩
    have hl' : l'.length = i := by simp at hl; omega
    have hmem : e * r * l'.prod ∈ pw F i := (pw F i).mul_mem_left _
      (DistributiveRightGoldie.mem_pw_of_list hl' fun x hx => hlN x (List.mem_append_left _ hx))
    have hee : e * (e * r * l'.prod) = e * r * l'.prod := by
      rw [← mul_assoc, ← mul_assoc, he.idem.eq]
    have := nd hF hK hd hQ he hx hex hmem hee hZ hx1 a (hlN a (by simp))
    rw [List.prod_append, List.prod_singleton, ← mul_assoc, ← mul_assoc]
    exact this

end Pairing

/-! ## Part 4: the deepest nonzero layer as a finite-dimensional vector space -/

section VectorSpace

open DistributiveUniformDim (IsCP)

variable {R : Type u} [Ring R]

/-- **Finite dimension from finite left uniform dimension**: if a division ring `D` acts on an
additive subgroup `C ⊆ R` so that the scalars `ι r` act as left multiplication by `r`, then
`D`-independent vectors span independent left ideals of `R`.  Mirror of
`DistributiveUniformDim.finiteDimensional_of_P_85_right`. -/
theorem finiteDimensional_of_P_85_left (h85 : P_85.left R) (C : AddSubgroup R)
    {D : Type*} [DivisionRing D] [Module D C] (ι : R → D)
    (hsmul : ∀ (r : R) (x : C), ((ι r • x : C) : R) = r * x) : FiniteDimensional D C := by
  classical
  by_contra hfin
  let b := Module.Basis.ofVectorSpace D C
  have hinf : (Module.Basis.ofVectorSpaceIndex D C).Infinite := fun hf =>
    hfin (FiniteDimensional.of_finite_basis b hf)
  let e := hinf.natEmbedding
  let v : ℕ → C := fun n => b (e n)
  have hv : LinearIndependent D v := b.linearIndependent.comp e e.injective
  apply h85
  refine ⟨fun n => Submodule.span R {(v n : R)}, fun n hn => hv.ne_zero n ?_, ?_⟩
  · have : (v n : R) ∈ Submodule.span R {(v n : R)} := Submodule.subset_span rfl
    have hn' : Submodule.span R {(v n : R)} = ⊥ := hn
    rw [hn', Submodule.mem_bot] at this
    exact Subtype.ext this
  rw [iSupIndep_def]
  intro i
  rw [Submodule.disjoint_def]
  intro z hz1 hz2
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz1
  have hle : (⨆ (j : ℕ) (_ : j ≠ i), Submodule.span R {(v j : R)}) ≤
      Submodule.span R {y | ∃ j, j ≠ i ∧ y = (v j : R)} := by
    refine iSup₂_le fun j hj => Submodule.span_mono ?_
    rintro _ rfl
    exact ⟨j, hj, rfl⟩
  obtain ⟨m, c, g, hsum⟩ := Submodule.mem_span_set'.mp (hle hz2)
  choose k hk hkg using fun l : Fin m => (g l).property
  have key : a * (v i : R) = ∑ l, c l * (v (k l) : R) := by
    rw [← smul_eq_mul, ← hsum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hkg l, smul_eq_mul]
  have hkeyC : ι a • v i = ∑ l, ι (c l) • v (k l) := by
    apply Subtype.ext
    rw [hsmul, AddSubgroup.val_finsetSum, key]
    exact Finset.sum_congr rfl fun l _ => (hsmul _ _).symm
  let f : ℕ →₀ D := (∑ l, Finsupp.single (k l) (ι (c l))) - Finsupp.single i (ι a)
  have hf : Finsupp.linearCombination D v f = 0 := by
    simp only [f, map_sub, map_sum, Finsupp.linearCombination_single]
    rw [hkeyC, sub_self]
  have hf0 := (linearIndependent_iff.mp hv) f hf
  have hfi : f i = 0 := by rw [hf0]; rfl
  have hιa : ι a = 0 := by
    simp only [f, Finsupp.sub_apply, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.single_eq_same] at hfi
    rw [Finset.sum_eq_zero fun l _ => by rw [Finsupp.single_apply, ite_eq_right (hk l)], zero_sub,
      neg_eq_zero] at hfi
    exact hfi
  rw [smul_eq_mul, ← hsmul, hιa, zero_smul, ZeroMemClass.coe_zero]

/-- **A two-sided subgroup killed on the left by `Q` as a vector space.**  An additive subgroup
`C ⊆ R`, stable under multiplication on both sides, killed on the left by a completely prime
ideal `Q` whose quotient is left Ore, on which every `a ∉ Q` acts bijectively on the left, is a
vector space over the left quotient division ring `D` of `R / Q` (acting through left
multiplication: `s⁻¹ a` sends `x` to the `z` with `s z = a x`), finite-dimensional when `R` has
finite left uniform dimension; right multiplication is `D`-linear. -/
theorem exists_vectorSpace_left {Q : Set R} (hQ : IsCP Q)
    (hore : ∀ x, x ∉ Q → ∀ u : R, ∃ c, c ∉ Q ∧ ∃ d, c * u - d * x ∈ Q) (h85 : P_85.left R)
    (C : AddSubgroup R) (c1 : ∀ r : R, ∀ x ∈ C, r * x ∈ C) (c2 : ∀ x ∈ C, ∀ r : R, x * r ∈ C)
    (c3 : ∀ z ∈ Q, ∀ x ∈ C, z * x = 0) (c4 : ∀ a ∉ Q, ∀ x ∈ C, a * x = 0 → x = 0)
    (c5 : ∀ a ∉ Q, ∀ x ∈ C, ∃ w ∈ C, a * w = x) :
    ∃ (D : Type u) (_ : DivisionRing D) (_ : Module D C) (_ : FiniteDimensional D C)
      (ψ : Rᵐᵒᵖ →+* Module.End D C), (∀ (y : Rᵐᵒᵖ) (x : C), (ψ y x : R) = x * y.unop) ∧
      ∀ d : D, ∃ a s : R, s ∉ Q ∧ ∀ x z : C, s * (z : R) = a * x → d • x = z := by
  classical
  let I : Ideal R :=
    { carrier := Q
      add_mem' := hQ.add_mem
      zero_mem' := hQ.zero_mem
      smul_mem' := fun c _ hx => hQ.mul_left c hx }
  have hI : ∀ x, x ∈ I ↔ x ∈ Q := fun _ => Iff.rfl
  have : I.IsTwoSided := ⟨fun b ha => hQ.mul_right b ha⟩
  let A := R ⧸ I
  have hmk0 : ∀ r : R, (Ideal.Quotient.mk I r : A) = 0 ↔ r ∈ Q := fun r =>
    (Ideal.Quotient.eq_zero_iff_mem).trans (hI r)
  have : Nontrivial A := ⟨⟨0, 1, fun h => hQ.one_not_mem ((hmk0 1).mp (by
    rw [map_one]; exact h.symm))⟩⟩
  have : NoZeroDivisors A := ⟨fun {a b} h => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, hmk0] at h
    rcases hQ.mem_or_mem h with h | h
    · exact Or.inl ((hmk0 a).mpr h)
    · exact Or.inr ((hmk0 b).mpr h)⟩
  have : IsDomain A := NoZeroDivisors.to_isDomain A
  have hlift : ∀ s : nonZeroDivisors A, ∃ t : R, t ∉ Q ∧ Ideal.Quotient.mk I t = s := by
    intro s
    obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (s : A)
    exact ⟨t, fun h => nonZeroDivisors.coe_ne_zero s (by rw [← ht]; exact (hmk0 t).mpr h), ht⟩
  have hore' : ∀ (a : A) (s : nonZeroDivisors A), ∃ (a' : A) (s' : nonZeroDivisors A),
      (s' : A) * a = a' * s := by
    intro a s
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨t, htQ, ht⟩ := hlift s
    obtain ⟨c, hc, d, hcd⟩ := hore t htQ u
    refine ⟨Ideal.Quotient.mk I d, ⟨Ideal.Quotient.mk I c,
      mem_nonZeroDivisors_of_ne_zero fun h => hc ((hmk0 c).mp h)⟩, ?_⟩
    simp only
    rw [← ht, ← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub, hmk0]
    exact hcd
  choose oreNum oreDenom hore_eq using hore'
  have : OreLocalization.OreSet (nonZeroDivisors A) :=
    { ore_right_cancel := fun r₁ r₂ s h => ⟨1, by
        rw [OneMemClass.coe_one, one_mul, one_mul]
        exact mul_right_cancel₀ (nonZeroDivisors.coe_ne_zero s) h⟩
      oreNum := oreNum
      oreDenom := oreDenom
      ore_eq := hore_eq }
  let Qd := OreLocalization (nonZeroDivisors A) A
  let E := Module.End ℤ C
  let lmul : R → E := fun r =>
    { toFun := fun x => ⟨r * (x : R), c1 r x x.property⟩
      map_add' := fun x y => Subtype.ext (mul_add _ _ _)
      map_smul' := fun n x => Subtype.ext (by
        change r * ((n • x : C) : R) = n • (r * (x : R))
        rw [AddSubgroup.coe_zsmul, mul_smul_comm]) }
  have lmul_apply : ∀ r (x : C), ((lmul r x : C) : R) = r * x := fun _ _ => rfl
  let ρR : R →+* E :=
    { toFun := lmul
      map_one' := by ext x; simp [lmul_apply]
      map_mul' := fun r s => by
        ext x
        change r * s * (x : R) = r * (s * (x : R))
        rw [mul_assoc]
      map_zero' := by ext x; simp [lmul_apply]
      map_add' := fun r s => by
        ext x
        change (r + s) * (x : R) = r * (x : R) + s * (x : R)
        rw [add_mul] }
  let ρ : A →+* E := Ideal.Quotient.lift I ρR fun a ha => by
    ext x
    simp [ρR, lmul_apply, c3 a ha x x.property]
  have hρ : ∀ r, ρ (Ideal.Quotient.mk I r) = lmul r := fun r => Ideal.Quotient.lift_mk I ρR _
  have hinj : ∀ t, t ∉ Q → Function.Injective (lmul t) := fun t htQ x y hxy => by
    have : t * ((x : R) - y) = 0 := by
      have := congrArg Subtype.val hxy
      simp only [lmul_apply] at this
      rw [mul_sub, this, sub_self]
    exact Subtype.ext (sub_eq_zero.mp (c4 t htQ _ (C.sub_mem x.property y.property) this))
  have hunit : ∀ s : nonZeroDivisors A, IsUnit (ρ s) := by
    intro s
    obtain ⟨t, htQ, ht⟩ := hlift s
    rw [← ht, hρ]
    refine (Module.End.isUnit_iff _).mpr ⟨hinj t htQ, fun x => ?_⟩
    obtain ⟨w, hw, hwt⟩ := c5 t htQ x x.property
    exact ⟨⟨w, hw⟩, Subtype.ext hwt⟩
  let fS : nonZeroDivisors A →* Eˣ :=
    { toFun := fun s => (hunit s).unit
      map_one' := Units.ext (by simp)
      map_mul' := fun a b => Units.ext (by simp) }
  have hfS : ∀ s, ((fS s : Eˣ) : E) = ρ s := fun s => IsUnit.unit_spec _
  let ψ0 : Qd →+* E := OreLocalization.universalHom ρ fS fun s => (hfS s).symm
  let _ : Module Qd C := Module.compHom C ψ0
  have smul_def : ∀ (d : Qd) (x : C), d • x = ψ0 d x := fun _ _ => rfl
  let rmul : R → E := fun y =>
    { toFun := fun x => ⟨(x : R) * y, c2 x x.property y⟩
      map_add' := fun x x' => Subtype.ext (add_mul _ _ _)
      map_smul' := fun n x => Subtype.ext (by
        change ((n • x : C) : R) * y = n • ((x : R) * y)
        rw [AddSubgroup.coe_zsmul, smul_mul_assoc]) }
  have rmul_apply : ∀ y (x : C), ((rmul y x : C) : R) = x * y := fun _ _ => rfl
  have hcomm : ∀ (y : R) (q : Qd), Commute (rmul y) (ψ0 q) := by
    intro y q
    have hρc : ∀ a : A, Commute (rmul y) (ρ a) := by
      intro a
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [hρ]
      ext x
      change r * (x : R) * y = r * ((x : R) * y)
      rw [mul_assoc]
    induction q using OreLocalization.ind with
    | _ a s =>
    rw [OreLocalization.universalHom_apply]
    refine Commute.mul_right (Commute.units_inv_right ?_) (hρc a)
    rw [hfS]
    exact hρc s
  let ψ : Rᵐᵒᵖ →+* Module.End Qd C :=
    { toFun := fun y =>
        { toFun := rmul y.unop
          map_add' := (rmul y.unop).map_add
          map_smul' := fun d x => by
            simp only [smul_def, RingHom.id_apply]
            exact congrArg (fun f : E => f x) (hcomm y.unop d).eq }
      map_one' := by ext x; exact mul_one (x : R)
      map_mul' := fun y z => by
        ext x
        change (x : R) * (z.unop * y.unop) = (x : R) * z.unop * y.unop
        rw [mul_assoc]
      map_zero' := by ext x; exact mul_zero (x : R)
      map_add' := fun y z => by ext x; exact mul_add (x : R) y.unop z.unop }
  have hfd : FiniteDimensional Qd C :=
    finiteDimensional_of_P_85_left h85 C
      (fun r => OreLocalization.numeratorRingHom (Ideal.Quotient.mk I r)) fun r x => by
        rw [smul_def]
        rw [show ψ0 (OreLocalization.numeratorRingHom (Ideal.Quotient.mk I r)) =
            ρ (Ideal.Quotient.mk I r) from OreLocalization.universalHom_commutes _ _ _, hρ]
        rfl
  refine ⟨Qd, inferInstance, inferInstance, hfd, ψ, fun y x => rfl, fun d => ?_⟩
  induction d using OreLocalization.ind with
  | _ a s =>
  obtain ⟨a0, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨t, htQ, ht⟩ := hlift s
  refine ⟨a0, t, htQ, fun x z hz => ?_⟩
  rw [smul_def, OreLocalization.universalHom_apply]
  apply hinj t htQ
  have h1 : lmul t * (((fS s)⁻¹ : Eˣ) : E) = (1 : E) := by
    rw [← hρ, ht, ← hfS]; exact Units.mul_inv _
  change (lmul t * (((fS s)⁻¹ : Eˣ) : E) * ρ (Ideal.Quotient.mk I a0)) x = lmul t z
  rw [h1, one_mul, hρ]
  exact Subtype.ext hz.symm

end VectorSpace

/-! ## Part 5: DCC on the divisible layer ideals -/

section Layers

open DistributiveUniformDim (IsCP)
open DistributiveRightGoldie (NN Good pw)
open LayerAnnihilatorDCC (IsDivLayer)

variable {R : Type u} [Ring R] {F : Finset (Set R)} (hF : ∀ Q ∈ F, IsCP Q)
  (hinc : ∀ Q ∈ F, ∀ Q' ∈ F, Q' ⊆ Q → Q' = Q)
  {K : ℕ} (hK : ∀ l : List R, l.length = K → (∀ x ∈ l, x ∈ NN F) → l.prod = 0)
  (hd : P_104.right R) (h85 : P_85.left R) (h89 : P_89.left R)
include hF hinc hK hd h85 h89

/-- **One component.**  For `Q ∈ F` with separating idempotent `e`, the `e`-components of the
divisible layer ideals of level `i` are measured by a natural number: the dimension of their
image under `x ↦ (x y)_{y ∈ Y}` in `T^Y`, where `T = e pw^{h-1}` (`h` least with `e pwʰ = 0`) is
a finite-dimensional space over the quotient division ring of `R / Q` and `Y ⊆ pw^{h-1-i}` is a
finite set of maximal image dimension (Hom bound), which detects `pwⁱ⁺¹` (total kernel). -/
theorem exists_measure {Q : Set R} (hQ : Q ∈ F) {e : R} (he : IsSep (F := F) Q e) {i : ℕ}
    (hi : 1 ≤ i) :
    ∃ μ : Ideal R → ℕ, ∀ V V' : Ideal R, IsDivLayer (Good F) (pw F) i V → V' ≤ pw F i →
      V ≤ V' → μ V ≤ μ V' ∧ (μ V = μ V' → ∀ x ∈ V', e * x ∈ V) := by
  classical
  have hore := fun x (hx : x ∉ Q) u =>
    DistributiveRightGoldieOre.left_ore hF hinc hK hd h85 h89 hQ hx u
  have hex : ∃ m, ∀ z ∈ pw F m, e * z = 0 := ⟨K, fun z hz => by
    rw [DistributiveRightGoldie.pw_eq_bot hK, Submodule.mem_bot] at hz; rw [hz, mul_zero]⟩
  let h := Nat.find hex
  have hh : ∀ z ∈ pw F h, e * z = 0 := Nat.find_spec hex
  have hmin : ∀ m < h, ¬ ∀ z ∈ pw F m, e * z = 0 := fun m hm => Nat.find_min hex hm
  by_cases hih : h ≤ i
  · refine ⟨fun _ => 0, fun V V' hV hV' _ => ⟨le_rfl, fun _ x hx => ?_⟩⟩
    rw [hh x (DistributiveRightGoldie.pw_antitone hih (hV' hx))]
    exact V.zero_mem
  push Not at hih
  have hh1 : 1 ≤ h - 1 := by omega
  -- the deepest nonzero `e`-layer `T`
  let T : AddSubgroup R :=
    { carrier := {z | z ∈ pw F (h - 1) ∧ e * z = z}
      add_mem' := fun ha hb => ⟨(pw F _).add_mem ha.1 hb.1, by rw [mul_add, ha.2, hb.2]⟩
      zero_mem' := ⟨(pw F _).zero_mem, mul_zero e⟩
      neg_mem' := fun ha => ⟨(pw F _).neg_mem ha.1, by rw [mul_neg, ha.2]⟩ }
  have hgood := fun a (ha : a ∉ Q) => good_of_not_mem hF hQ he ha
  -- left division in the `e`-component of `pwᵐ`, `m ≥ 1`
  have hdivE : ∀ {m : ℕ}, 1 ≤ m → ∀ a, a ∉ Q → ∀ x ∈ pw F m, e * x = x →
      ∃ w ∈ pw F m, e * w = w ∧ a * w = x := by
    intro m hm a ha x hx hex
    obtain ⟨w, hw, hwx⟩ := DistributiveRightGoldie.exists_mul_eq_of_mem_pw hF hK hd hm
      (hgood a ha) hx
    have hew : e * (e * w) = e * w := by rw [← mul_assoc, he.idem.eq]
    refine ⟨e * w, (pw F m).mul_mem_left e hw, hew, ?_⟩
    rw [← good_mul_eq hew, ← mul_assoc, ← he.central, mul_assoc, hwx, hex]
  obtain ⟨D, _, _, _, ψ, hψ, hfrac⟩ := exists_vectorSpace_left (hF Q hQ) hore h85 T
    (fun r x hx => ⟨(pw F _).mul_mem_left r hx.1, by rw [← mul_assoc, he.central, mul_assoc, hx.2]⟩)
    (fun x hx r => ⟨pw_mul_right hF hx.1 r, by rw [← mul_assoc, hx.2]⟩)
    (fun z hz x hx => by
      have h1 := mul_mem_pw_succ_of_mem' hF hQ he hx.1 hx.2 hz
      rw [show h - 1 + 1 = h by omega] at h1
      have h2 := hh _ h1
      rwa [← mul_assoc, he.central, mul_assoc, hx.2] at h2)
    (fun a ha x _ hax => DistributiveRightGoldie.eq_zero_of_mul_eq_zero hF hK hd h89
      (hgood a ha) (by rw [good_mul_eq (show e * x = x from ‹x ∈ T›.2), hax]))
    (fun a ha x hx => by
      obtain ⟨w, hw, hew, hwx⟩ := hdivE hh1 a ha x hx.1 hx.2
      exact ⟨w, ⟨hw, hew⟩, hwx⟩)
  -- the vectors `(x y)_{y ∈ Y}`
  let j := h - 1 - i
  let XS := {x : R // x ∈ pw F i ∧ e * x = x}
  have hmemT : ∀ (x : XS) (y : pw F j), (x : R) * y ∈ T := fun x y => by
    refine ⟨?_, by rw [← mul_assoc, x.property.2]⟩
    have := mul_mem_pw_add hF x.property.1 y.property
    rwa [show i + j = h - 1 by omega] at this
  let vec : (Y : Finset (pw F j)) → XS → (Y → T) := fun Y x y => ⟨(x : R) * (y : pw F j), hmemT x y⟩
  let L : (Y : Finset (pw F j)) → Set R → Submodule D (Y → T) := fun Y W =>
    Submodule.span D {f | ∃ x : XS, (x : R) ∈ W ∧ f = vec Y x}
  -- the Hom bound
  have hbound : ∀ Y W, finrank D (L Y W) ≤ finrank D T := by
    intro Y W
    refine finrank_le_of_stephenson (S := Rᵐᵒᵖ) (φ := ψ) hd (L Y W) fun y y' => ?_
    obtain ⟨α, c, d, h1, h2⟩ := PIRDistributive.exists_stephenson_right hd
      ((y : pw F j) : R) ((y' : pw F j) : R)
    refine ⟨MulOpposite.op α, MulOpposite.op c, MulOpposite.op d, fun ℓ hℓ => ?_⟩
    let g1 : (Y → T) →ₗ[D] T := (ψ (MulOpposite.op α)).comp (LinearMap.proj y) -
      (ψ (MulOpposite.op c)).comp (LinearMap.proj y')
    let g2 : (Y → T) →ₗ[D] T := (ψ (1 - MulOpposite.op α)).comp (LinearMap.proj y') -
      (ψ (MulOpposite.op d)).comp (LinearMap.proj y)
    have hle : L Y W ≤ LinearMap.ker g1 ⊓ LinearMap.ker g2 := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, -, rfl⟩
      refine ⟨?_, ?_⟩ <;> rw [SetLike.mem_coe, LinearMap.mem_ker] <;> apply Subtype.ext <;>
        simp only [g1, g2, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.proj_apply,
          AddSubgroup.coe_sub, hψ, ZeroMemClass.coe_zero, vec, MulOpposite.unop_op,
          MulOpposite.unop_sub, MulOpposite.unop_one, sub_eq_zero, mul_assoc]
      · rw [h1]
      · rw [h2]
    have h1' := hle hℓ
    exact ⟨sub_eq_zero.mp (LinearMap.mem_ker.mp h1'.1), sub_eq_zero.mp (LinearMap.mem_ker.mp h1'.2)⟩
  -- the total kernel
  have htk : ∀ x : XS, (∀ y : pw F j, (x : R) * y = 0) → (x : R) ∈ pw F (i + 1) :=
    fun x hx => mem_pw_succ_of_mul_eq_zero hF hK hd hQ he hmin j i (by omega) x x.property.1 x.property.2
      fun y hy => hx ⟨y, hy⟩
  -- a finite test set of maximal image dimension
  let fr : Finset (pw F j) → ℕ := fun Y => finrank D (L Y Set.univ)
  obtain ⟨Y0, hY0⟩ : ∃ Y0, ∀ Y, fr Y ≤ fr Y0 := by
    have hbdd : BddAbove (Set.range fr) := ⟨finrank D T, by rintro _ ⟨Y, rfl⟩; exact hbound Y _⟩
    obtain ⟨Y0, hY0⟩ := Nat.sSup_mem (Set.range_nonempty fr) hbdd
    exact ⟨Y0, fun Y => hY0 ▸ le_csSup hbdd ⟨Y, rfl⟩⟩
  have hkey : ∀ x : XS, vec Y0 x = 0 → (x : R) ∈ pw F (i + 1) := by
    intro x hx
    refine htk x fun y => ?_
    let Y1 := insert y Y0
    let r : (Y1 → T) →ₗ[D] (Y0 → T) :=
      LinearMap.funLeft D T fun z : Y0 => ⟨z, Finset.mem_insert_of_mem z.property⟩
    have hrv : ∀ x : XS, r (vec Y1 x) = vec Y0 x := fun x => rfl
    have hmap : (L Y1 Set.univ).map r = L Y0 Set.univ := by
      rw [Submodule.map_span]
      congr 1
      ext f
      constructor
      · rintro ⟨g, ⟨x, -, rfl⟩, rfl⟩
        exact ⟨x, trivial, (hrv x)⟩
      · rintro ⟨x, -, rfl⟩
        exact ⟨vec Y1 x, ⟨x, trivial, rfl⟩, hrv x⟩
    have hfr := finrank_eq_map_add_inf_ker (L Y1 Set.univ) r
    rw [hmap] at hfr
    have h0 : finrank D ↥(L Y1 Set.univ ⊓ LinearMap.ker r) = 0 := by
      have := hY0 Y1; simp only [fr] at this; omega
    rw [Submodule.finrank_eq_zero] at h0
    have hmem : vec Y1 x ∈ L Y1 Set.univ ⊓ LinearMap.ker r :=
      ⟨Submodule.subset_span ⟨x, trivial, rfl⟩, LinearMap.mem_ker.mpr (by rw [hrv, hx])⟩
    rw [h0, Submodule.mem_bot] at hmem
    have := congrArg (fun f => ((f ⟨y, Finset.mem_insert_self y Y0⟩ : T) : R)) hmem
    simpa [vec] using this
  -- the image of a divisible layer ideal is a subspace
  have hclosed : ∀ V : Ideal R, IsDivLayer (Good F) (pw F) i V → ∀ f ∈ L Y0 V,
      ∃ x : XS, (x : R) ∈ V ∧ f = vec Y0 x := by
    intro V hV
    let G : Submodule D (Y0 → T) :=
      { carrier := {f | ∃ x : XS, (x : R) ∈ V ∧ f = vec Y0 x}
        add_mem' := by
          rintro _ _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩
          refine ⟨⟨x₁ + x₂, (pw F i).add_mem x₁.property.1 x₂.property.1, by rw [mul_add, x₁.property.2, x₂.property.2]⟩,
            V.add_mem hx₁ hx₂, funext fun y => Subtype.ext ?_⟩
          simp [vec, add_mul]
        zero_mem' := ⟨⟨0, (pw F i).zero_mem, mul_zero e⟩, V.zero_mem,
          funext fun y => Subtype.ext (by simp [vec])⟩
        smul_mem' := by
          rintro d _ ⟨x, hx, rfl⟩
          obtain ⟨a, t, ht, hfr⟩ := hfrac d
          obtain ⟨z, hz, hez, hzx⟩ := hdivE hi t ht (a * x) ((pw F i).mul_mem_left a x.property.1)
            (by rw [← mul_assoc, he.central, mul_assoc, x.property.2])
          have hzV : z ∈ V := hV.2.2 _ (hgood t ht) z hz (by
            rw [good_mul_eq hez, hzx]; exact V.mul_mem_left a hx)
          refine ⟨⟨z, hz, hez⟩, hzV, funext fun y => hfr _ _ ?_⟩
          change t * (z * _) = a * ((x : R) * _)
          rw [← mul_assoc, hzx, mul_assoc] }
    exact fun f hf => (Submodule.span_le (p := G)).mpr (fun f hf => hf) hf
  refine ⟨fun V => finrank D (L Y0 V), fun V V' hV hV' hle => ?_⟩
  have hmono : L Y0 V ≤ L Y0 V' :=
    Submodule.span_mono fun f ⟨x, hx, hf⟩ => ⟨x, hle hx, hf⟩
  refine ⟨Submodule.finrank_mono hmono, fun heq x hx => ?_⟩
  have hLeq : L Y0 V = L Y0 V' := Submodule.eq_of_le_of_finrank_eq hmono heq
  let ex : XS := ⟨e * x, (pw F i).mul_mem_left e (hV' hx), by rw [← mul_assoc, he.idem.eq]⟩
  have hexL : vec Y0 ex ∈ L Y0 V := hLeq ▸ Submodule.subset_span ⟨ex, V'.mul_mem_left e hx, rfl⟩
  obtain ⟨x0, hx0V, hx0⟩ := hclosed V hV _ hexL
  let df : XS := ⟨e * x - x0, (pw F i).sub_mem ex.property.1 x0.property.1, by rw [mul_sub, ex.property.2, x0.property.2]⟩
  have hdf : vec Y0 df = 0 := by
    funext y
    apply Subtype.ext
    have := congrArg (fun f => ((f y : T) : R)) hx0
    simp only [vec, ex] at this
    simp [vec, df, sub_mul, this]
  have h1 := hV.1 (hkey df hdf)
  have : e * x = (e * x - x0) + x0 := by abel
  rw [this]
  exact V.add_mem h1 hx0V

/-- **DCC on the divisible layer ideals** (input F4 of `T_101327`).  Sum the measures of
`exists_measure` over the separating central idempotents of the members of `F`: since
`1 - ∑ e_Q ∈ N`, equal measures force equal layer ideals. -/
theorem wellFoundedLT_layer {i : ℕ} (hi : 1 ≤ i) :
    WellFoundedLT {V : Ideal R // IsDivLayer (Good F) (pw F) i V} := by
  classical
  have hsep : ∀ Q ∈ F, ∃ e, IsSep (F := F) Q e := by
    intro Q hQ
    obtain ⟨e, h1, h2, h3, h4, h5⟩ :=
      DistributiveRightGoldieOre.exists_central_sep hF hinc hK hd hQ
    exact ⟨e, ⟨h1, h2, h3, h4, h5⟩⟩
  choose! e he using hsep
  have hμ := fun Q (hQ : Q ∈ F) =>
    exists_measure hF hinc hK hd h85 h89 hQ (he Q hQ) hi
  choose! μ hμ using hμ
  let m : Ideal R → ℕ := fun V => ∑ Q ∈ F, μ Q V
  have hsum : 1 - ∑ Q ∈ F, e Q ∈ NN F := by
    intro Q₀ hQ₀
    rw [← Finset.add_sum_erase _ _ hQ₀, sub_add_eq_sub_sub]
    refine (hF Q₀ hQ₀).sub_mem (he Q₀ hQ₀).one_sub_mem ?_
    refine Finset.sum_induction _ (· ∈ Q₀) (fun _ _ => (hF Q₀ hQ₀).add_mem) (hF Q₀ hQ₀).zero_mem
      fun Q hQ => (he Q (Finset.mem_of_mem_erase hQ)).mem_other Q₀ hQ₀
        (Finset.ne_of_mem_erase hQ).symm
  have hstrict : ∀ V V' : {V : Ideal R // IsDivLayer (Good F) (pw F) i V}, V < V' →
      m V.val < m V'.val := by
    rintro ⟨V, hV⟩ ⟨V', hV'⟩ hlt
    have hle : V ≤ V' := hlt.le
    have hmono : ∀ Q ∈ F, μ Q V ≤ μ Q V' := fun Q hQ =>
      (hμ Q hQ V V' hV hV'.2.1 hle).1
    by_contra hge
    have heq : ∀ Q ∈ F, μ Q V = μ Q V' := by
      by_contra hne
      push Not at hne
      obtain ⟨Q, hQ, hne⟩ := hne
      exact hge (Finset.sum_lt_sum hmono ⟨Q, hQ, lt_of_le_of_ne (hmono Q hQ) hne⟩)
    apply hlt.not_ge
    change V' ≤ V
    intro x hx
    have hx' : (1 - ∑ Q ∈ F, e Q) * x ∈ V := hV.1 (by
      rw [add_comm]
      exact mul_mem_pw_add hF (DistributiveRightGoldie.NN_subset_pw_one hsum) (hV'.2.1 hx))
    have hsplit : x = (1 - ∑ Q ∈ F, e Q) * x + ∑ Q ∈ F, e Q * x := by
      rw [sub_mul, one_mul, Finset.sum_mul]; abel
    rw [hsplit]
    exact V.add_mem hx' (V.sum_mem fun Q hQ => (hμ Q hQ V V' hV hV'.2.1 hle).2 (heq Q hQ) x hx)
  exact ⟨(Subrelation.wf (fun {a b} h => hstrict a b h)
    (InvImage.wf (fun V : {V : Ideal R // IsDivLayer (Good F) (pw F) i V} => m V.val)
      wellFounded_lt)).apply⟩

end Layers

end DistributiveLayerDim

end DartLean
