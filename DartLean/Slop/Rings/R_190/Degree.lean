module

public import DartLean.Slop.Rings.R_190.P_9
public import DartLean.Slop.Rings.R_190.NormalForm
public import DartLean.Slop.Rings.R_190.KerAug

@[expose] public section

namespace DartLean

variable {prm : R_190.Param}

/-- **Every additive commutator of `R_190` is nilpotent.**  The augmentation `R_190 → ℚ(X)` has
commutative image, so `uv - vu` lies in `ker aug`, which is nil (`Nil.lean`).

Consequently `R_190` contains **no** free subalgebra on two or more generators: in a free algebra
over a field the commutator of two free generators is a nonzero element of a domain, hence not
nilpotent.  So DART's recorded reason for `RING_000190 × PROP_000051`, *"has a free subalgebra on
more than one element"*, is incorrect (the boolean is not). -/
theorem commutator_isNilpotent_190 (u v : (R_190 prm)) : IsNilpotent (u * v - v * u) :=
  isNilpotent_of_augQ_eq_zero_190 (by rw [map_sub, map_mul, map_mul, mul_comm, sub_self])

/-- A block word all of whose exponents exceed its own length carries no Rowen relator: a bad
window would need `k ≥ L + 1`, hence length `2ᵏ + 2 > L`. -/
theorem not_badL190_of_large_190 {l : List ℕ} {L : ℕ} (hlen : l.length ≤ L)
    (hent : ∀ j ∈ l, L + 1 ≤ j) : ¬ BadL190 l := by
  rintro ⟨k, hk, t, ht, hlent, hle⟩
  have htne : t ≠ [] := by
    intro h
    rw [h] at hlent
    simp at hlent
  obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil t htne
  have h1 : L + 1 ≤ j := hent j (ht.subset hj)
  have h2 : j ≤ k := hle j hj
  have h3 : t.length ≤ l.length := ht.length_le
  have h5 : k < 2 ^ k := Nat.lt_two_pow_self
  omega

/-- The normal form of a pure block word. -/
theorem evL_coreProd_190 (prm : R_190.Param) {l : List ℕ} (hpos : ∀ j ∈ l, 0 < j) (hb : ¬ BadL190 l) (hne : l ≠ []) :
    evL_190 prm (coreProd_190 prm l)
      = Finsupp.single (some (false, (⟨l, hpos, hb⟩ : GL190), false, one_S190 prm)) 1 := by
  have hc : coreProd_190 prm l
      = core_190 prm 0 ((⟨l, hpos, hb⟩ : GL190) : GL190).val 0
        * ιR_190 prm ((one_S190 prm : SIdx190 prm) : RatFunc ℚ) := by
    rw [show ((one_S190 prm : SIdx190 prm) : RatFunc ℚ) = 1 from rfl, map_one, mul_one, core_190,
      pow_zero, pow_zero, one_mul, mul_one]
  rw [hc, evL_word_false_false_190 ⟨l, hpos, hb⟩ hne (one_S190 prm)]

/-! # The letter-length filtration of `RING_000190`

On the normal-form module `W190` the letter length `deg190` of a basis word is respected by the
three generators: `ℚ(X)` acts by scalars (same word), while `a·` and `b·` raise the letter length
by one or kill the word.  So `DegSub190 n` (normal forms supported on words of length `≥ n`) is
stable under every `rhoR_190 x`, and pushed up one step by `J = (a, b)`.

Pulling back along the (injective) normal form `evL_190` gives a separated `J`-filtration of
left ideals `F190 n` (`P_176`), and `K190 n = {x | x R ⊆ F190 n}` is a chain of nonzero two-sided
ideals with zero intersection (`P_178`); `β_{n+2}^{n+1} ∈ K190 n` is nonzero. -/

/-- Letter length of a normal-form word `aᵋ β_l b^δ · s`. -/
def deg190 (prm : R_190.Param) : Idx190 prm → ℕ
  | none => 0
  | some (ε, l, δ, _) => cond ε 1 0 + 2 * l.val.length + cond δ 1 0

/-- Normal forms supported on words of letter length `≥ n`. -/
noncomputable def DegSub190 (prm : R_190.Param) (n : ℕ) : Submodule ℚ (W190 prm) :=
  Finsupp.supported (RatFunc ℚ) ℚ {ω | n ≤ deg190 prm ω}

theorem mem_DegSub190 (prm : R_190.Param) {n : ℕ} {w : W190 prm} : w ∈ DegSub190 prm n ↔ ∀ ω ∈ w.support, n ≤ deg190 prm ω := by
  rw [DegSub190, Finsupp.mem_supported]
  rfl

theorem single_mem_DegSub190 {n : ℕ} {ω : Idx190 prm} (c : RatFunc ℚ) (h : n ≤ deg190 prm ω) :
    Finsupp.single ω c ∈ DegSub190 prm n :=
  Finsupp.single_mem_supported ℚ c h

theorem DegSub190_anti (prm : R_190.Param) {m n : ℕ} (h : m ≤ n) : DegSub190 prm n ≤ DegSub190 prm m :=
  Finsupp.supported_mono fun _ hω => le_trans h hω

theorem mem_DegSub190_zero (w : W190 prm) : w ∈ DegSub190 prm 0 :=
  (mem_DegSub190 prm).mpr fun _ _ => Nat.zero_le _

theorem eq_zero_of_forall_mem_DegSub190 {w : W190 prm} (h : ∀ n, w ∈ DegSub190 prm n) : w = 0 := by
  ext ω
  by_contra hne
  have := (mem_DegSub190 prm).mp (h (deg190 prm ω + 1)) ω (Finsupp.mem_support_iff.mpr hne)
  omega

theorem map_mem_DegSub190_of_single {φ : W190 prm →ₗ[ℚ] (W190 prm)} {m n : ℕ}
    (h : ∀ ω c, n ≤ deg190 prm ω → φ (Finsupp.single ω c) ∈ DegSub190 prm m) {w : W190 prm}
    (hw : w ∈ DegSub190 prm n) : φ w ∈ DegSub190 prm m := by
  rw [← Finsupp.sum_single w, Finsupp.sum, map_sum]
  exact Submodule.sum_mem _ fun ω hω => h ω _ ((mem_DegSub190 prm).mp hw ω hω)

theorem lsumOf190_mem {p : Submodule ℚ (W190 prm)} {g : SIdx190 prm → W190 prm} (h : ∀ t, g t ∈ p)
    (e : RatFunc ℚ) : lsumOf190 g e ∈ p := by
  rw [lsumOf190_apply, Finsupp.sum]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (h t)

theorem alphaOp190_mem_DegSub190 {n : ℕ} {w : W190 prm} (hw : w ∈ DegSub190 prm n) :
    alphaOp190 prm w ∈ DegSub190 prm (n + 1) := by
  refine map_mem_DegSub190_of_single (fun ω c hω => ?_) hw
  rw [alphaOp190_single]
  rcases ω with _ | ⟨ε, l, d, s⟩
  · simp only [deg190, Nat.le_zero] at hω
    subst hω
    exact lsumOf190_mem (fun t => single_mem_DegSub190 _ (by simp [deg190])) c
  · cases ε
    · simp only [alphaTgt190, mu1Of190_apply]
      refine Submodule.smul_mem _ _ (single_mem_DegSub190 _ ?_)
      simp only [deg190, Bool.cond_false, Bool.cond_true] at hω ⊢
      omega
    · simp only [alphaTgt190, LinearMap.zero_apply]
      exact Submodule.zero_mem _

theorem betaOp190_mem_DegSub190 {n : ℕ} {w : W190 prm} (hw : w ∈ DegSub190 prm n) :
    betaOp190 prm w ∈ DegSub190 prm (n + 1) := by
  classical
  refine map_mem_DegSub190_of_single (fun ω c hω => ?_) hw
  rw [betaOp190_single]
  rcases ω with _ | ⟨ε, l, d, s⟩
  · simp only [deg190, Nat.le_zero] at hω
    subst hω
    exact lsumOf190_mem (fun t => single_mem_DegSub190 _ (by simp [deg190])) c
  · cases ε
    · simp only [betaTgt190, LinearMap.zero_apply]
      exact Submodule.zero_mem _
    · simp only [betaTgt190]
      refine lsumOf190_mem (fun t => ?_) c
      rcases blockIdx190 t with _ | j
      · exact Submodule.zero_mem _
      · simp only [Option.elim_some]
        rw [consW190]
        split_ifs with h
        · refine single_mem_DegSub190 _ ?_
          simp only [deg190, Bool.cond_false, Bool.cond_true, List.length_cons] at hω ⊢
          omega
        · exact Submodule.zero_mem _

theorem scalOp190_mem_DegSub190 {n : ℕ} (e : RatFunc ℚ) {w : W190 prm} (hw : w ∈ DegSub190 prm n) :
    scalOp190 prm e w ∈ DegSub190 prm n := by
  refine map_mem_DegSub190_of_single (fun ω c hω => ?_) hw
  change e • Finsupp.single ω c ∈ DegSub190 prm n
  rw [Finsupp.smul_single]
  exact single_mem_DegSub190 _ hω

/-- The elements of `R_190` whose action preserves every `DegSub190 n`. -/
noncomputable def presSub190 (prm : R_190.Param) : Subring (R_190 prm) where
  carrier := {x | ∀ n w, w ∈ DegSub190 prm n → rhoR_190 prm x w ∈ DegSub190 prm n}
  mul_mem' {x y} hx hy n w hw := by
    rw [map_mul, mul_apply_eq_comp]; exact hx n _ (hy n w hw)
  one_mem' n w hw := by rw [map_one, one_apply_eq_self]; exact hw
  add_mem' {x y} hx hy n w hw := by
    rw [map_add, LinearMap.add_apply]; exact add_mem (hx n w hw) (hy n w hw)
  zero_mem' n w _ := by rw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
  neg_mem' {x} hx n w hw := by
    rw [map_neg, LinearMap.neg_apply]; exact neg_mem (hx n w hw)

theorem presSub190_eq_top (prm : R_190.Param) : presSub190 prm = ⊤ := by
  rw [eq_top_iff, ← R_190_gen, Subring.closure_le]
  rintro x (⟨e, rfl⟩ | hx)
  · intro n w hw
    rw [rhoR_190_ιR]
    exact scalOp190_mem_DegSub190 e hw
  · rcases hx with rfl | rfl
    · intro n w hw
      rw [rhoR_190_a]
      exact DegSub190_anti prm (Nat.le_succ n) (alphaOp190_mem_DegSub190 hw)
    · intro n w hw
      rw [rhoR_190_b]
      exact DegSub190_anti prm (Nat.le_succ n) (betaOp190_mem_DegSub190 hw)

theorem rhoR_190_mem_DegSub190 (x : (R_190 prm)) {n : ℕ} {w : W190 prm} (hw : w ∈ DegSub190 prm n) :
    rhoR_190 prm x w ∈ DegSub190 prm n := by
  have hx : x ∈ presSub190 prm := by rw [presSub190_eq_top]; trivial
  exact hx n w hw

theorem rhoR_190_mem_DegSub190_succ {x : (R_190 prm)} (hx : augQ_190 prm x = 0) {n : ℕ} {w : W190 prm}
    (hw : w ∈ DegSub190 prm n) : rhoR_190 prm x w ∈ DegSub190 prm (n + 1) := by
  have hx' := (ker_augQ_190_eq_span_ab prm x).mp hx
  clear hx
  revert n w
  induction hx' using TwoSidedIdeal.span_induction with
  | mem y hy =>
      intro n w hw
      rcases hy with rfl | rfl
      · rw [rhoR_190_a]; exact alphaOp190_mem_DegSub190 hw
      · rw [rhoR_190_b]; exact betaOp190_mem_DegSub190 hw
  | zero => intro n w _; rw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
  | add y z _ _ hy hz =>
      intro n w hw
      rw [map_add, LinearMap.add_apply]; exact add_mem (hy hw) (hz hw)
  | neg y _ hy =>
      intro n w hw
      rw [map_neg, LinearMap.neg_apply]; exact neg_mem (hy hw)
  | left_absorb r y _ hy =>
      intro n w hw
      rw [map_mul, mul_apply_eq_comp]; exact rhoR_190_mem_DegSub190 r (hy hw)
  | right_absorb y r _ hy =>
      intro n w hw
      rw [map_mul, mul_apply_eq_comp]; exact hy (rhoR_190_mem_DegSub190 _ hw)

/-- The left ideal of elements whose normal form has letter length `≥ n`. -/
noncomputable def F190 (prm : R_190.Param) (n : ℕ) : Ideal (R_190 prm) where
  carrier := {x | evL_190 prm x ∈ DegSub190 prm n}
  add_mem' {x y} hx hy := by
    change evL_190 prm (x + y) ∈ DegSub190 prm n
    rw [map_add]; exact add_mem hx hy
  zero_mem' := by change evL_190 prm 0 ∈ DegSub190 prm n; rw [map_zero]; exact Submodule.zero_mem _
  smul_mem' c x hx := by
    change evL_190 prm (c * x) ∈ DegSub190 prm n
    rw [evL_mul_190]; exact rhoR_190_mem_DegSub190 c hx

theorem mem_F190 (prm : R_190.Param) {n : ℕ} {x : (R_190 prm)} : x ∈ F190 prm n ↔ evL_190 prm x ∈ DegSub190 prm n := Iff.rfl

theorem F190_zero (prm : R_190.Param) : F190 prm 0 = ⊤ := by
  ext x; simp [mem_F190, mem_DegSub190_zero]

theorem F190_anti (prm : R_190.Param) {m n : ℕ} (h : m ≤ n) : F190 prm n ≤ F190 prm m := fun _ hx => DegSub190_anti prm h hx

theorem mul_mem_F190_succ {x y : (R_190 prm)} (hx : augQ_190 prm x = 0) {n : ℕ} (hy : y ∈ F190 prm n) :
    x * y ∈ F190 prm (n + 1) := by
  rw [mem_F190, evL_mul_190]; exact rhoR_190_mem_DegSub190_succ hx hy

theorem eq_zero_of_forall_mem_F190 {x : (R_190 prm)} (h : ∀ n, x ∈ F190 prm n) : x = 0 := by
  apply evL_190_injective prm
  rw [map_zero]
  exact eq_zero_of_forall_mem_DegSub190 h

/-- The two-sided ideal `{x | x R ⊆ F190 n}`. -/
noncomputable def K190 (prm : R_190.Param) (n : ℕ) : TwoSidedIdeal (R_190 prm) :=
  TwoSidedIdeal.mk' {x | ∀ r, x * r ∈ F190 prm n}
    (fun r => by rw [zero_mul]; exact (F190 prm n).zero_mem)
    (fun {x y} hx hy r => by rw [add_mul]; exact (F190 prm n).add_mem (hx r) (hy r))
    (fun {x} hx r => by rw [neg_mul]; exact (F190 prm n).neg_mem (hx r))
    (fun {x y} hy r => by rw [mul_assoc]; exact (F190 prm n).mul_mem_left x (hy r))
    (fun {x y} hx r => by rw [mul_assoc]; exact hx (y * r))

theorem mem_K190 (prm : R_190.Param) {n : ℕ} {x : (R_190 prm)} : x ∈ K190 prm n ↔ ∀ r, x * r ∈ F190 prm n := by
  simp [K190]

theorem list_prod_mul_mem_F190 (prm : R_190.Param) :
    ∀ l : List (R_190 prm), (∀ j ∈ l, augQ_190 prm j = 0) → ∀ r, l.prod * r ∈ F190 prm l.length
  | [], _, r => by rw [List.length_nil, F190_zero]; trivial
  | j :: l, h, r => by
      rw [List.prod_cons, mul_assoc, List.length_cons]
      exact mul_mem_F190_succ (h j (by simp))
        (list_prod_mul_mem_F190 prm l (fun i hi => h i (by simp [hi])) r)

/-- `β_{n+2}^{n+1}`, a nonzero element of `K190 n`. -/
theorem exists_ne_zero_mem_K190 (prm : R_190.Param) (n : ℕ) : ∃ x, x ≠ 0 ∧ x ∈ K190 prm n := by
  set l : List ℕ := List.replicate (n + 1) (n + 2) with hl
  have hpos : ∀ j ∈ l, 0 < j := by
    intro j hj
    have := List.eq_of_mem_replicate (show j ∈ List.replicate (n + 1) (n + 2) from hj)
    omega
  have hb : ¬ BadL190 l :=
    not_badL190_of_large_190 (L := n + 1) (by simp [hl])
      (fun j hj => by
        have := List.eq_of_mem_replicate (show j ∈ List.replicate (n + 1) (n + 2) from hj)
        omega)
  have hne : l ≠ [] := by simp [hl]
  refine ⟨coreProd_190 prm l, ?_, ?_⟩
  · intro h0
    have := evL_coreProd_190 prm hpos hb hne
    rw [h0, map_zero] at this
    exact (Finsupp.single_ne_zero.mpr (one_ne_zero (α := RatFunc ℚ))) this.symm
  · rw [mem_K190]
    intro r
    have := list_prod_mul_mem_F190 prm (l.map (beta_190 prm))
      (fun j hj => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hj
        exact augQ_190_beta prm i) r
    rw [List.length_map, hl, List.length_replicate] at this
    exact F190_anti prm (Nat.le_succ n) this

end DartLean
