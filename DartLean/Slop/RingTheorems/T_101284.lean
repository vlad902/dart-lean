module

public import DartLean.RingProperties.P_76.Def
public import DartLean.RingProperties.P_84.Def
public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.Completion.LinearCompact
public import DartLean.Slop.Duo.DuoTransferHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_101284` — duo ∧ uniserial ∧ linearly compact ⟹ FPF on both sides

**Statement.**  *duo (left) ∧ duo (right) ∧ uniserial (right) ∧ linearly compact (right) ⟹
FPF (left) ∧ FPF (right)*.

**Citation** (`T_101284/CITE.yaml`): M. Behboodi, G. Behboodi Eskandari, *Local duo rings whose
finitely generated modules are direct sums of cyclics*, Indian J. Pure Appl. Math. 46 (2015)
59–72, Theorem 3.5, (6) ⟹ (1) and (8): a local duo ring that is uniserial with every `R ⧸ I`
(`I ≠ 0`) linearly compact is left and right FGC.  FGC gives FPF at once: a faithful finite direct
sum of cyclics `R ⧸ Iᵢ` has `⋂ Iᵢ = 0` (the `Iᵢ` are two-sided), and the `Iᵢ` form a chain, so
some `Iᵢ = 0` and `R` is a summand.  The Lean proof below does not use the FGC theorem.

**Proof (left FPF; the right one is the same argument for `Rᵐᵒᵖ`).**  Duo on both sides gives
`a R = R a` for all `a`, so uniserial and linearly compact transfer between the sides
(`P_76_left_of_duo`, `DuoTransfer.P_170_left_of_duo`).

1. *Finitely presented case* (`exists_unit_solution`, Smith normal form one pivot at a time).
   Let `M = Rⁿ ⧸ R^p A` be faithful.  Pick an entry `a` of `A` whose ideal `R a` is largest; every
   entry is `r a = a r'`.  Clearing the pivot's column by row operations and its row by column
   operations splits `M ≅ R ⧸ R a ⊕ M'` with `M'` presented by a `p × (n-1)` matrix `B`.  Then
   `R a ∩ ann M' ⊆ ann M = 0`; the chain gives `ann M' = 0` (as `a ≠ 0`).  By induction `M'` has a
   map to `R` with a unit value on a basis vector, and it lifts to `M`.
2. *General case* (`P_79_left_of_chain`).  Let `M = Rⁿ ⧸ K` be finitely generated and faithful.  For
   each finite `s ⊆ K` step 1 gives a column `y` with `v ⬝ y = 0` (`v ∈ s`) and `y i = 1`.  Some `i`
   occurs cofinally (pigeonhole over `Fin n`).  The sets `{y : v ⬝ y = 0 (v ∈ s), y i = 1}` are cosets
   of right submodules of `Rⁿ`, finitely solvable, so `R_R` linearly compact (hence `Rⁿ_R`,
   `IsLinearlyCompact.funFin`) gives a common `z`.  Then `v ↦ v ⬝ z` kills `K` and sends `eᵢ` to
   `1`, so `M ↠ R`.

-/

namespace DuoChainFPF

open MulOpposite

variable {R : Type u} [Ring R]

/-- In a chain of ideals, a finite nonempty family has a largest member. -/
theorem exists_max_of_chain (hchain : ∀ I J : Ideal R, I ≤ J ∨ J ≤ I) {ι : Type*} [Finite ι]
    [Nonempty ι] (f : ι → Ideal R) : ∃ i₀, ∀ i, f i ≤ f i₀ := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, s.Nonempty → ∃ i₀ ∈ s, ∀ i ∈ s, f i ≤ f i₀ := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a => exact ⟨a, by simp, fun i hi => by simp_all⟩
    | cons a s ha hs ih =>
      obtain ⟨i₀, hi₀, hmax⟩ := ih
      rcases hchain (f a) (f i₀) with h | h
      · exact ⟨i₀, Finset.mem_cons_of_mem hi₀, fun i hi => by
          rcases Finset.mem_cons.mp hi with rfl | hi
          · exact h
          · exact hmax i hi⟩
      · exact ⟨a, Finset.mem_cons_self a s, fun i hi => by
          rcases Finset.mem_cons.mp hi with rfl | hi
          · exact le_rfl
          · exact (hmax i hi).trans h⟩
  obtain ⟨i₀, -, h⟩ := key Finset.univ Finset.univ_nonempty
  exact ⟨i₀, fun i => h i (Finset.mem_univ i)⟩

/-- The (two-sided) annihilator of `(Fin n → R) ⧸ K`: all `r` with `r • (Fin n → R) ⊆ K`. -/
def annQ {n : ℕ} (K : Submodule R (Fin n → R)) : Ideal R where
  carrier := {r | ∀ v : Fin n → R, r • v ∈ K}
  add_mem' {a b} ha hb v := by rw [add_smul]; exact K.add_mem (ha v) (hb v)
  zero_mem' v := by rw [zero_smul]; exact K.zero_mem
  smul_mem' c r hr v := by rw [smul_eq_mul, mul_smul]; exact K.smul_mem c (hr v)

theorem mem_annQ {n : ℕ} {K : Submodule R (Fin n → R)} {r : R} :
    r ∈ annQ K ↔ ∀ v : Fin n → R, r • v ∈ K := Iff.rfl

/-- **Finitely presented case** (Smith normal form, one pivot at a time).  Let `R` be a nontrivial
ring in which `a R ⊆ R a` and `R a ⊆ a R` for every `a`, and whose left ideals form a chain.  If the
finitely presented left module `Rⁿ ⧸ R^p A` (rows of `A`) is faithful, then it has a homomorphism to
`R` whose value on some basis vector is a unit: a column `y` with `A y = 0` and `y i` a unit. -/
theorem exists_unit_solution [Nontrivial R] (hL : ∀ a b : R, a * b ∈ Ideal.span {a})
    (hR : ∀ a b : R, ∃ c, b * a = a * c) (hchain : ∀ I J : Ideal R, I ≤ J ∨ J ≤ I) :
    ∀ (n p : ℕ) (A : Fin p → Fin n → R),
      (∀ r : R, (∀ v : Fin n → R, r • v ∈ Submodule.span R (Set.range A)) → r = 0) →
      ∃ y : Fin n → R, (∀ k, ∑ j, A k j * y j = 0) ∧ ∃ i, IsUnit (y i) := by
  intro n
  induction n with
  | zero =>
    intro p A hA
    exact absurd (hA 1 fun v => by
      rw [Subsingleton.elim v 0, smul_zero]; exact Submodule.zero_mem _) one_ne_zero
  | succ n ih =>
    intro p A hA
    by_cases hz : ∀ k j, A k j = 0
    · exact ⟨Pi.single 0 1, fun k => by simp [hz], 0, by simp⟩
    simp only [not_forall] at hz
    obtain ⟨k₁, j₁, hk₁⟩ := hz
    have : Nonempty (Fin p × Fin (n + 1)) := ⟨(k₁, j₁)⟩
    obtain ⟨⟨k₀, j₀⟩, hmax⟩ :=
      exists_max_of_chain hchain (fun kj : Fin p × Fin (n + 1) => Ideal.span {A kj.1 kj.2})
    set a := A k₀ j₀ with ha_def
    have hent : ∀ k j, A k j ∈ Ideal.span {a} := fun k j =>
      hmax (k, j) (Ideal.mem_span_singleton_self _)
    -- `A k j₀ = r k * a`
    choose r hr using fun k => (Ideal.mem_span_singleton'.mp (hent k j₀))
    -- `A k₀ (j₀.succAbove u) = a * c u`
    have hc : ∀ u : Fin n, ∃ c, A k₀ (j₀.succAbove u) = a * c := fun u => by
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp (hent k₀ (j₀.succAbove u))
      obtain ⟨c, hc⟩ := hR a t
      exact ⟨c, ht ▸ hc⟩
    choose c hc using hc
    have hspan_mul : ∀ x y : R, x ∈ Ideal.span {a} → x * y ∈ Ideal.span {a} := by
      intro x y hx
      obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hx
      rw [mul_assoc]
      exact Ideal.mul_mem_left _ t (hL a y)
    let B : Fin p → Fin n → R := fun k u => A k (j₀.succAbove u) - r k * A k₀ (j₀.succAbove u)
    -- the vector `w` with `a • w = A k₀`
    let w : Fin (n + 1) → R := Fin.insertNth j₀ 1 c
    have hw : a • w = A k₀ := by
      funext j
      refine Fin.succAboveCases j₀ ?_ (fun u => ?_) j
      · simp [w, ha_def]
      · simp [w, hc u]
    -- key: `Ra ∩ ann(M_B) ⊆ ann(M_A)`
    have key : ∀ s : R, s ∈ Ideal.span {a} → s ∈ annQ (Submodule.span R (Set.range B)) →
        s ∈ annQ (Submodule.span R (Set.range A)) := by
      intro s hs hsB v
      set v'' : Fin (n + 1) → R := v - v j₀ • w with hv''
      have hv''0 : v'' j₀ = 0 := by simp [hv'', w]
      have hdecomp : s • v = (s * v j₀) • w + s • v'' := by
        rw [hv'', smul_sub, smul_smul]; abel
      rw [hdecomp]
      refine Submodule.add_mem _ ?_ ?_
      · obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp (hspan_mul s (v j₀) hs)
        rw [← ht, mul_smul, hw]
        exact Submodule.smul_mem _ t (Submodule.subset_span ⟨k₀, rfl⟩)
      · obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp
          (hsB (fun u => v'' (j₀.succAbove u)))
        have heq : s • v'' = ∑ k, d k • (A k - r k • A k₀) := by
          funext j
          refine Fin.succAboveCases j₀ ?_ (fun u => ?_) j
          · simp only [Pi.smul_apply, smul_eq_mul, hv''0, mul_zero, Finset.sum_apply,
              Pi.sub_apply, hr, ← ha_def, sub_self]
            simp
          · have := congrFun hd u
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, B] at this
            simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.sub_apply]
            rw [← this]
        rw [heq]
        refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
        exact Submodule.sub_mem _ (Submodule.subset_span ⟨k, rfl⟩)
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨k₀, rfl⟩))
    have ha0 : a ≠ 0 := by
      intro h0
      exact hk₁ (by simpa [h0] using hent k₁ j₁)
    have hB : ∀ s : R, (∀ v : Fin n → R, s • v ∈ Submodule.span R (Set.range B)) → s = 0 := by
      intro s hs
      rcases hchain (Ideal.span {a}) (annQ (Submodule.span R (Set.range B))) with h | h
      · exact absurd (hA a (key a (Ideal.mem_span_singleton_self a)
          (h (Ideal.mem_span_singleton_self a)))) ha0
      · exact hA s (key s (h hs) hs)
    obtain ⟨y', hy', i, hi⟩ := ih p B hB
    refine ⟨Fin.insertNth j₀ (-(∑ u, c u * y' u)) y', fun k => ?_, j₀.succAbove i, by simpa⟩
    rw [Fin.sum_univ_succAbove _ j₀]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    have hBk := hy' k
    simp only [B, sub_mul, Finset.sum_sub_distrib, hc, mul_assoc, ← Finset.mul_sum] at hBk
    rw [← hr k, sub_eq_zero.mp hBk, mul_neg, mul_assoc, neg_add_cancel]


/-- `exists_unit_solution` for a finite set `s` of relations, normalized so that the unit entry
is `1`. -/
theorem exists_one_solution [Nontrivial R] (hL : ∀ a b : R, a * b ∈ Ideal.span {a})
    (hR : ∀ a b : R, ∃ c, b * a = a * c) (hchain : ∀ I J : Ideal R, I ≤ J ∨ J ≤ I) {n : ℕ}
    (s : Finset (Fin n → R))
    (hs : ∀ r : R, (∀ v : Fin n → R, r • v ∈ Submodule.span R (s : Set (Fin n → R))) → r = 0) :
    ∃ y : Fin n → R, (∀ v ∈ s, ∑ j, v j * y j = 0) ∧ ∃ i, y i = 1 := by
  let A : Fin s.card → Fin n → R := fun k => (s.equivFin.symm k : Fin n → R)
  have hrange : Set.range A = (s : Set (Fin n → R)) := by
    ext v
    refine ⟨?_, fun hv => ⟨s.equivFin ⟨v, hv⟩, by simp [A]⟩⟩
    rintro ⟨k, rfl⟩
    exact (s.equivFin.symm k).property
  obtain ⟨y, hy, i, ⟨u, hu⟩⟩ :=
    exists_unit_solution hL hR hchain n s.card A (by rw [hrange]; exact hs)
  refine ⟨fun j => y j * ↑u⁻¹, fun v hv => ?_, i, by simp [← hu]⟩
  obtain ⟨k, hk⟩ : ∃ k, A k = v := by rw [← Set.mem_range, hrange]; exact hv
  have := hy k
  rw [hk] at this
  simp only [← mul_assoc, ← Finset.sum_mul, this, zero_mul]

/-- Let `R` be a ring with `a R ⊆ R a` and `R a ⊆ a R` for
every `a`, whose left ideals form a chain, and with `R_R` linearly compact.  Then `R` is left FPF:
every finitely generated faithful left module maps onto `R`. -/
theorem P_79_left_of_chain (hL : ∀ a b : R, a * b ∈ Ideal.span {a})
    (hR : ∀ a b : R, ∃ c, b * a = a * c) (hchain : ∀ I J : Ideal R, I ≤ J ∨ J ≤ I)
    (hlc : P_170.right R) : P_79.{u}.left R := by
  classical
  intro M _ _ hfin hfaith
  cases subsingleton_or_nontrivial R with
  | inl _ => exact ⟨0, 0, fun r => ⟨0, Subsingleton.elim _ _⟩⟩
  | inr _ =>
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' R M
  set K := LinearMap.ker π with hK
  -- faithfulness of `Rⁿ ⧸ K`
  have hKf : ∀ r : R, (∀ v : Fin n → R, r • v ∈ K) → r = 0 := by
    intro r hr
    refine FaithfulSMul.eq_of_smul_eq_smul (α := M) fun m => ?_
    obtain ⟨v, rfl⟩ := hπ m
    rw [zero_smul, ← map_smul]
    exact hr v
  let ι := {s : Finset (Fin n → R) // (s : Set (Fin n → R)) ⊆ K}
  have hsol : ∀ s : ι, ∃ y : Fin n → R, (∀ v ∈ s.val, ∑ j, v j * y j = 0) ∧ ∃ i, y i = 1 := by
    intro s
    refine exists_one_solution hL hR hchain s.val fun r hr => hKf r fun v => ?_
    exact Submodule.span_le.mpr s.property (hr v)
  choose y hy i hi using hsol
  -- pigeonhole: some coordinate is the unit coordinate cofinally
  have hcof : ∃ i₀, ∀ s : ι, ∃ t : ι, s.val ⊆ t.val ∧ i t = i₀ := by
    by_contra h
    simp only [not_exists, not_forall, not_and] at h
    choose S hS using h
    let U : ι := ⟨Finset.univ.biUnion fun j => (S j).val, by
      intro v hv
      simp only [Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true,
        Set.mem_iUnion] at hv
      obtain ⟨j, hj⟩ := hv
      exact (S j).property hj⟩
    exact hS (i U) U (Finset.subset_biUnion_of_mem (fun j => (S j).val) (Finset.mem_univ _)) rfl
  obtain ⟨i₀, hcof⟩ := hcof
  choose T hTs hTi using hcof
  -- the system of congruences in the right module `Rⁿ` (as a left `Rᵐᵒᵖ`-module)
  let N : ι → Submodule Rᵐᵒᵖ (Fin n → Rᵐᵒᵖ) := fun s =>
    { carrier := {z | (∀ v ∈ s.val, ∑ j, v j * unop (z j) = 0) ∧ unop (z i₀) = 0}
      add_mem' := by
        rintro z z' ⟨hz, hz0⟩ ⟨hz', hz'0⟩
        refine ⟨fun v hv => ?_, by simp [hz0, hz'0]⟩
        simp [mul_add, Finset.sum_add_distrib, hz v hv, hz' v hv]
      zero_mem' := ⟨fun v _ => by simp, by simp⟩
      smul_mem' := by
        rintro c z ⟨hz, hz0⟩
        refine ⟨fun v hv => ?_, by simp [hz0]⟩
        simp only [Pi.smul_apply, smul_eq_mul, unop_mul, ← mul_assoc, ← Finset.sum_mul,
          hz v hv, zero_mul] }
  let cc : ι → Fin n → Rᵐᵒᵖ := fun s j => op (y (T s) j)
  have hmem : ∀ (s t : ι), s.val ⊆ t.val → (fun j => op (y (T t) j)) - cc s ∈ N s := by
    intro s t hst
    refine ⟨fun v hv => ?_, ?_⟩
    · simp only [Pi.sub_apply, unop_sub, unop_op, cc, mul_sub, Finset.sum_sub_distrib]
      rw [hy (T t) v (hTs t (hst hv)), hy (T s) v (hTs s hv), sub_self]
    · simp only [Pi.sub_apply, unop_sub, unop_op, cc]
      have h1 := hi (T t)
      have h2 := hi (T s)
      rw [hTi] at h1 h2
      rw [h1, h2, sub_self]
  have hfs : ∀ F : Finset ι, ∃ x, ∀ s ∈ F, x - cc s ∈ N s := by
    intro F
    let U : ι := ⟨F.biUnion (·.val), by
      intro v hv
      simp only [Finset.coe_biUnion, Set.mem_iUnion] at hv
      obtain ⟨s, -, hs⟩ := hv
      exact s.property hs⟩
    exact ⟨fun j => op (y (T U) j), fun s hs =>
      hmem s U (Finset.subset_biUnion_of_mem (·.val) hs)⟩
  obtain ⟨x, hx⟩ := ((IsLinearlyCompact.funFin hlc n)).system N cc hfs
  let z : Fin n → R := fun j => unop (x j)
  have hzK : ∀ v ∈ K, ∑ j, v j * z j = 0 := by
    intro v hv
    let s : ι := ⟨{v}, by simpa using hv⟩
    have h1 := (hx s).1 v (Finset.mem_singleton_self v)
    simp only [Pi.sub_apply, unop_sub, cc, unop_op, mul_sub, Finset.sum_sub_distrib] at h1
    rw [hy (T s) v (hTs s (Finset.mem_singleton_self v)), sub_zero] at h1
    exact h1
  have hzi : z i₀ = 1 := by
    let s : ι := ⟨∅, by simp⟩
    have h1 := (hx s).2
    simp only [Pi.sub_apply, unop_sub, cc, unop_op, sub_eq_zero] at h1
    have h2 := hi (T s)
    rw [hTi] at h2
    rw [show z i₀ = unop (x i₀) from rfl, h1, h2]
  let g : (Fin n → R) →ₗ[R] R := ∑ j, (LinearMap.proj j : (Fin n → R) →ₗ[R] R).smulRight (z j)
  have hg : ∀ v, g v = ∑ j, v j * z j := fun v => by simp [g]
  have hKg : K ≤ LinearMap.ker g := fun v hv => by
    rw [LinearMap.mem_ker, hg]; exact hzK v hv
  let e := π.quotKerEquivOfSurjective hπ
  let f : M →ₗ[R] R := (K.liftQ g hKg).comp e.symm.toLinearMap
  have hf : ∀ v, f (π v) = g v := by
    intro v
    have : e.symm (π v) = K.mkQ v := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    simp [f, this]
  refine ⟨1, f.comp (LinearMap.proj 0), fun r => ⟨fun _ => π (Pi.single i₀ r), ?_⟩⟩
  simp only [LinearMap.comp_apply, LinearMap.proj_apply, hf, hg]
  rw [Finset.sum_eq_single i₀ (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
    (by simp), Pi.single_eq_same, hzi, mul_one]


/-- Left duo: `a R ⊆ R a`. -/
theorem mul_mem_span_of_P_84_left (hduo : P_84.left R) (a b : R) : a * b ∈ Ideal.span {a} := by
  have := hduo (Ideal.span {a})
  exact Ideal.mul_mem_right b _ (Ideal.mem_span_singleton_self a)

/-- Right duo: `R a ⊆ a R`. -/
theorem exists_mul_eq_of_P_84_right (hduo : P_84.right R) (a b : R) : ∃ c, b * a = a * c := by
  have := hduo (Ideal.span {op a})
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp
    (Ideal.mul_mem_right (op b) _ (Ideal.mem_span_singleton_self (op a)))
  exact ⟨unop c, by simpa using congrArg unop hc.symm⟩

/-- Under left duo, a chain of right ideals makes the left ideals a chain. -/
theorem P_76_left_of_duo (hduo : P_84.left R) (h76 : P_76.right R) : P_76.left R := by
  intro I J
  rcases h76 (DistributiveQuasiDuo.opIdeal hduo I) (DistributiveQuasiDuo.opIdeal hduo J) with h | h
  · exact Or.inl ((DuoTransfer.opIdeal_le_iff hduo).mp h)
  · exact Or.inr ((DuoTransfer.opIdeal_le_iff hduo).mp h)

/-- Left-handed core of `T_101284`. -/
theorem P_79_left_of_duo_chain_lc (hL : P_84.left R) (hR : P_84.right R) (h76 : P_76.left R)
    (hlc : P_170.right R) : P_79.{u}.left R :=
  P_79_left_of_chain (mul_mem_span_of_P_84_left hL) (exists_mul_eq_of_P_84_right hR) h76 hlc

end DuoChainFPF

variable {R : Type u} [Ring R]

open DuoChainFPF in
/-- **T_101284** (DaRT side codes `2 ∧ 3 ∧ 3 ∧ 3 ⟹ 2 ∧ 3`): *duo (left) ∧ duo (right) ∧
uniserial (right) ∧ linearly compact (right) ⟹ FPF (left) ∧ FPF (right)*. -/
@[dart_ring_theorem]
theorem T_101284 :
    P_84.left R ∧ P_84.right R ∧ P_76.right R ∧ P_170.right R →
      P_79.{u}.left R ∧ P_79.{u}.right R := by
  rintro ⟨hL, hR, h76, hlc⟩
  refine ⟨P_79_left_of_duo_chain_lc hL hR (P_76_left_of_duo hL h76) hlc, ?_⟩
  -- the mirror: apply the core to `Rᵐᵒᵖ`
  exact P_79_left_of_duo_chain_lc (R := Rᵐᵒᵖ) hR (RingProperty.right_op_of_left R hL) h76
    (RingProperty.right_op_of_left R (DuoTransfer.P_170_left_of_duo hL hlc))

end DartLean
