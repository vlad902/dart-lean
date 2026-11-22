module

public import DartLean.Slop.Radicals.PrimitiveFixedVector
public import DartLean.Slop.Rings.R_163.Properties
public import DartLean.Slop.Rings.R_163.Words

@[expose] public section

namespace DartLean

/-! # `RING_000163` is left primitive (`PROP_000074`)

Camillo–Nielsen's McCoy ring (V. Camillo, P. P. Nielsen, *McCoy rings and zero-divisors*,
J. Pure Appl. Algebra **212** (2008) 599–615, §3).  The proof is a *twisted regular module*, the
argument of `R_59/P_74.lean` transplanted to the word representation `Phi163` of
`PowerSeries.lean` (which is injective, so no normal-form basis is needed).

For every `r ≠ 0` pick a finite variable set `T r` with `r ∈ adj163 (T r)`, a word `u₀ r` of
`Φ r`, and a level `N r ≥ lvl163 (T r)`, injective in `r`.  The fresh letters
`X_r = x_∅`, `Y_r = y_∅` at level `N r` are born above every letter of `r`, and pairwise distinct.
Put `φ_r z = Φ(z)(u₀ r ++ [X_r])` (a single coefficient), and
`L₀ = ∑ R · Y_r r X_r` (a left ideal).

* `φ_r (r X_r) = Φ(r)(u₀ r) = 1`, since `Φ(r X_r) = Φ(r) · [X_r]` (`Phi_mul_Xe`).
* `φ_r` vanishes on `L₀`: words of `z Y_m m X_m` end in `X_m` (wrong last letter for `m ≠ r`)
  and contain `Y_m` (absent from `u₀ r ++ [X_r]` for `m = r`).
* `V = R/L₀ × 𝔽₂`, with `Y_r (z̄, t) = (Y_r z̄, φ_r z)`, `X_r (z̄, t) = (X_r z̄ + t X̄_r, 0)` and every
  other letter acting on the first factor only.  This respects the relations (the only
  nontrivial check is `s y_S` with `s = Y_r ∈ S`, where `φ_r (y_S z) = 0` because every word of
  `y_S z` starts with `y_S`, born above `u₀ r`).
* `Y_r · r · X_r` fixes `v₀ = (0, 1)`: `(0,1) ↦ (X̄_r, 0) ↦ (r X_r, 0) ↦ (0, φ_r (r X_r)) = (0, 1)`;
  the middle step holds because no letter of `r` is `Y_r`, and the other `Y_j` see
  `φ_j = 0` on words ending in `X_r`.

`PrimitiveFixedVector.P_74_left_of_fixed` concludes. -/

namespace R_163

open Finsupp

/-! ### Word lemmas -/

/-- Corrections only fire on a base-letter head. -/
lemma corr163_of_not_g {u h : Let163} (hh : ∀ g, h ≠ .g g) (t : List Let163) :
    corr163 u h t = 0 := by
  cases h with
  | g v => exact absurd rfl (hh v)
  | x m S =>
      rcases u with ((_ | _) | (_ | _) | _ | _) | _ | _ <;> rfl
  | y m S =>
      rcases u with ((_ | _) | (_ | _) | _ | _) | _ | _ <;> rfl

lemma coeff_eq_zero_of_mem {P : List Let163 → Prop} {v : V163} (hv : v ∈ wordsSat163 P)
    {q : List Let163} (hq : ¬ P q) : v q = 0 := by
  rw [wordsSat163, Finsupp.mem_supported] at hv
  by_contra h
  exact hq (hv (Finsupp.mem_support_iff.mpr h))

lemma actL163_mem_of_forall {Q : List Let163 → Prop} {u : Let163}
    (hu : ∀ q, act163 u q ∈ wordsSat163 Q) (v : V163) : actL163 u v ∈ wordsSat163 Q := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | single w c =>
      rw [← Finsupp.smul_single_one, map_smul, actL163_e163]
      exact Submodule.smul_mem _ c (hu w)

lemma Phi163_mul (z w : R_163) : Phi163 (z * w) = rho163 z (Phi163 w) := by
  rw [Phi163, map_mul, mul_apply_eq_comp, Phi163]

lemma Phi163_v163 (v : Var163) : Phi163 (v163 v) = e163 [canon163 v] := by
  rw [Phi163, rho163_v163, actL163_e163, act163_nil]

lemma Phi163_add (a b : R_163) : Phi163 (a + b) = Phi163 a + Phi163 b := by
  simp [Phi163]

lemma Phi163_smul (c : ZMod 2) (a : R_163) : Phi163 (c • a) = c • Phi163 a := by
  simp [Phi163]

/-- Coefficient of a right concatenation by a word. -/
lemma cat163_e163_apply_append (v : V163) (q w : List Let163) :
    cat163 v (e163 q) (w ++ q) = v w := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [cat163_add_left, Finsupp.add_apply, ha, hb, Finsupp.add_apply]
  | single p c =>
      rw [← Finsupp.smul_single_one, cat163_smul_left, cat163_e163, Finsupp.smul_apply,
        Finsupp.smul_apply]
      classical
      simp only [Finsupp.single_apply, List.append_left_inj]

lemma cat163_e163_mem (v : V163) (q : List Let163) :
    cat163 v (e163 q) ∈ wordsSat163 (fun p => ∃ w, p = w ++ q) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [cat163_add_left]; exact add_mem ha hb
  | single w c =>
      rw [← Finsupp.smul_single_one, cat163_smul_left, cat163_e163]
      exact Submodule.smul_mem _ c (e163_mem_wordsSat163 ⟨w, rfl⟩)

/-! #### (A1) Ending in a non-base letter -/

/-- "The word ends in `X`". -/
def EndsIn (X : Let163) (q : List Let163) : Prop := ∃ w, q = w ++ [X]

lemma act163_mem_endsIn {X : Let163} (hX : ∀ g, X ≠ .g g) (u : Let163) (q : List Let163)
    (hq : EndsIn X q) : act163 u q ∈ wordsSat163 (EndsIn X) := by
  obtain ⟨w, rfl⟩ := hq
  by_cases hw : w = []
  · subst hw
    by_cases hk : kill163 u X
    · rw [List.nil_append, act163_cons_of_kill _ hk]; exact zero_mem _
    · rw [List.nil_append, act163_cons_of_not_kill _ hk, corr163_of_not_g hX, add_zero]
      exact e163_mem_wordsSat163 ⟨[u], rfl⟩
  · rw [act163_append u hw]
    exact cat163_e163_mem _ _

lemma Phi163_mul_mem_endsIn {X : Let163} (hX : ∀ g, X ≠ .g g) (z : R_163) {w : R_163}
    (hw : Phi163 w ∈ wordsSat163 (EndsIn X)) : Phi163 (z * w) ∈ wordsSat163 (EndsIn X) := by
  rw [Phi163_mul]
  exact rho163_mem_wordsSat163_of_forall (fun u q hq => act163_mem_endsIn hX u q hq) z hw

/-! #### (A2) Containing a non-base letter -/

lemma act163_mem_contains {Y : Let163} (hY : ∀ g, Y ≠ .g g) (u : Let163) (q : List Let163)
    (hq : Y ∈ q) : act163 u q ∈ wordsSat163 (Y ∈ ·) := by
  cases q with
  | nil => simp at hq
  | cons h t =>
      by_cases hk : kill163 u h
      · rw [act163_cons_of_kill _ hk]; exact zero_mem _
      · rw [act163_cons_of_not_kill _ hk]
        refine add_mem (e163_mem_wordsSat163 (List.mem_cons_of_mem _ hq)) ?_
        by_cases hYh : Y = h
        · subst hYh
          rw [corr163_of_not_g hY]
          exact zero_mem _
        · have ht : Y ∈ t := by
            rcases List.mem_cons.mp hq with h' | h'
            · exact absurd h' hYh
            · exact h'
          refine wordsSat163_mono ?_ (corr163_mem u h t)
          rintro _ ⟨g, g', rfl⟩
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)

/-- Every word produced by `y_S` starts with `y_S`. -/
lemma act163_y_mem_head (m : ℕ) (S : Finset (Sig163 m)) (q : List Let163) :
    act163 (.y m S) q ∈ wordsSat163 (fun p => ∃ t, p = .y m S :: t) := by
  cases q with
  | nil => exact e163_mem_wordsSat163 ⟨[], rfl⟩
  | cons h t =>
      by_cases hk : kill163 (.y m S) h
      · rw [act163_cons_of_kill _ hk]; exact zero_mem _
      · rw [act163_cons_of_not_kill _ hk, corr163_y, add_zero]
        exact e163_mem_wordsSat163 ⟨_, rfl⟩

lemma Phi163_vy_mul_mem_head {m : ℕ} (S : Finset (Sig163 m)) (z : R_163) :
    Phi163 (v163 (vy S) * z) ∈ wordsSat163 (fun p => ∃ t, p = .y m S :: t) := by
  rw [Phi163_mul_v163, canon163_vy]
  exact actL163_mem_of_forall (act163_y_mem_head m S) _

/-! #### Birth levels of all letters -/

/-- "Every letter is born at level `≤ M`". -/
def AllBirth (M : ℕ) (q : List Let163) : Prop := ∀ l ∈ q, l.birth ≤ M

lemma Phi163_mem_allBirth {T : Finset Var163} {x : R_163} (hx : x ∈ adj163 T) :
    Phi163 x ∈ wordsSat163 (AllBirth (lvl163 T)) := by
  refine rho163_mem_wordsSat163 (fun v hv q hq => ?_) hx
    (e163_mem_wordsSat163 (fun l hl => absurd hl List.not_mem_nil))
  have hu : (canon163 v).birth ≤ lvl163 T :=
    (birth_canon163_le v).trans (Finset.le_sup (f := Sigma.fst) hv)
  cases q with
  | nil =>
      rw [act163_nil]
      exact e163_mem_wordsSat163 (by
        intro l hl
        rw [List.mem_singleton] at hl
        exact hl ▸ hu)
  | cons h t =>
      by_cases hk : kill163 (canon163 v) h
      · rw [act163_cons_of_kill _ hk]; exact zero_mem _
      · rw [act163_cons_of_not_kill _ hk]
        refine add_mem (e163_mem_wordsSat163 ?_) ?_
        · intro l hl
          rcases List.mem_cons.mp hl with rfl | hl
          · exact hu
          · exact hq l hl
        · refine wordsSat163_mono ?_ (corr163_mem _ h t)
          rintro _ ⟨g, g', rfl⟩ l hl
          rcases List.mem_cons.mp hl with rfl | hl
          · exact Nat.zero_le _
          rcases List.mem_cons.mp hl with rfl | hl
          · exact Nat.zero_le _
          exact hq l (List.mem_cons_of_mem _ hl)

/-! #### (A4) A fresh `x`-letter on the right -/

/-- A letter born at level `≤ N` does not kill `x_{S'}` at level `N`. -/
lemma not_kill163_x_of_birth_le {u : Let163} {N : ℕ} (hu : u.birth ≤ N)
    (S' : Finset (Sig163 N)) : ¬ kill163 u (.x N S') := by
  rintro (h1 | h2)
  · cases u with
    | x m S =>
        rcases h1 with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨s, _, hs⟩
        · cases hj
        · cases hj
        · have := birth_canonSig163_le m s
          rw [hs] at this
          change N + 1 ≤ m at this
          change m + 1 ≤ N at hu
          omega
    | _ => exact h1
  · exact h2

lemma act163_append_x {u : Let163} {N : ℕ} (hu : u.birth ≤ N) (S' : Finset (Sig163 N))
    (w : List Let163) : act163 u (w ++ [.x N S']) = cat163 (act163 u w) (e163 [.x N S']) := by
  by_cases hw : w = []
  · subst hw
    rw [List.nil_append, act163_cons_of_not_kill _ (not_kill163_x_of_birth_le hu S'),
      corr163_of_not_g (by intro g h; cases h), add_zero, act163_nil, cat163_e163]
    rfl
  · exact act163_append u hw _

lemma rho163_cat_x {T : Finset Var163} {N : ℕ} (hN : lvl163 T ≤ N) (S' : Finset (Sig163 N))
    {r : R_163} (hr : r ∈ adj163 T) (v : V163) :
    rho163 r (cat163 v (e163 [.x N S'])) = cat163 (rho163 r v) (e163 [.x N S']) := by
  set E := e163 [.x N S']
  let S : Subalgebra (ZMod 2) R_163 :=
    { carrier := {r | ∀ v, rho163 r (cat163 v E) = cat163 (rho163 r v) E}
      mul_mem' := fun {a b} ha hb v => by
        rw [map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hb, ha]
      one_mem' := fun v => by rw [map_one, one_apply_eq_self, one_apply_eq_self]
      add_mem' := fun {a b} ha hb v => by
        rw [map_add, LinearMap.add_apply, LinearMap.add_apply, ha, hb, cat163_add_left]
      zero_mem' := fun v => by simp
      algebraMap_mem' := fun c v => by
        rw [AlgHom.commutes, Module.algebraMap_end_apply, Module.algebraMap_end_apply,
          cat163_smul_left] }
  have hle : adj163 T ≤ S := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨w, hw, rfl⟩ v
    rw [rho163_v163]
    have hu : (canon163 w).birth ≤ N :=
      (birth_canon163_le w).trans ((Finset.le_sup (f := Sigma.fst) (by simpa using hw)).trans hN)
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [cat163_add_left, map_add, ha, hb, map_add, cat163_add_left]
    | single q c =>
        rw [← Finsupp.smul_single_one, cat163_smul_left, map_smul, map_smul, cat163_smul_left,
          cat163_e163, actL163_e163, actL163_e163, act163_append_x hu]
  exact hle hr v

/-! ### The data attached to each element -/

lemma countable_R_163 : Countable R_163 := P_149_R_163

/-- An injection `R₁₆₃ → ℕ`. -/
noncomputable def enc : R_163 → ℕ :=
  (@Countable.exists_injective_nat R_163 countable_R_163).choose

lemma enc_injective : Function.Injective enc :=
  (@Countable.exists_injective_nat R_163 countable_R_163).choose_spec

/-- A finite variable set generating a subalgebra containing `r`. -/
noncomputable def T (r : R_163) : Finset Var163 := (exists_adj163 r).choose

lemma mem_T (r : R_163) : r ∈ adj163 (T r) := (exists_adj163 r).choose_spec

/-- The level of the fresh letters attached to `r`. -/
noncomputable def N (r : R_163) : ℕ := Nat.pair (enc r) (lvl163 (T r))

lemma N_injective : Function.Injective N := fun _ _ h =>
  enc_injective (Nat.pair_eq_pair.mp h).1

lemma lvl_le_N (r : R_163) : lvl163 (T r) ≤ N r := Nat.right_le_pair _ _

/-- The fresh letter `X_r = x_∅` at level `N r`. -/
noncomputable def Xl (r : R_163) : Let163 := .x (N r) ∅
/-- The fresh letter `Y_r = y_∅` at level `N r`. -/
noncomputable def Yl (r : R_163) : Let163 := .y (N r) ∅
/-- `X_r` in `R₁₆₃`. -/
noncomputable def Xe (r : R_163) : R_163 := v163 (vx (∅ : Finset (Sig163 (N r))))
/-- `Y_r` in `R₁₆₃`. -/
noncomputable def Ye (r : R_163) : R_163 := v163 (vy (∅ : Finset (Sig163 (N r))))

lemma Xl_injective : Function.Injective Xl := fun _ _ h => by
  simp only [Xl, Let163.x.injEq] at h
  exact N_injective h.1

lemma Yl_injective : Function.Injective Yl := fun _ _ h => by
  simp only [Yl, Let163.y.injEq] at h
  exact N_injective h.1

lemma Xl_not_g (r : R_163) : ∀ g, Xl r ≠ .g g := fun _ h => by cases h
lemma Yl_not_g (r : R_163) : ∀ g, Yl r ≠ .g g := fun _ h => by cases h

lemma Phi163_Xe (r : R_163) : Phi163 (Xe r) = e163 [Xl r] := Phi163_v163 _

/-- `Φ(a X_r) = Φ(a) · [X_r]` for `a` built from letters below `N r`. -/
lemma Phi163_mul_Xe {a : R_163} {T' : Finset Var163} (ha : a ∈ adj163 T') (r : R_163)
    (hT : lvl163 T' ≤ N r) : Phi163 (a * Xe r) = cat163 (Phi163 a) (e163 [Xl r]) := by
  have := rho163_cat_x hT ∅ ha (e163 [])
  rw [cat163_e163, List.nil_append] at this
  rw [Phi163_mul, Phi163_Xe]
  exact this

open Classical in
/-- A word of `Φ r` (the empty word when `r = 0`). -/
noncomputable def u0 (r : R_163) : List Let163 :=
  if h : (Phi163 r).support.Nonempty then h.choose else []

lemma u0_mem {r : R_163} (hr : r ≠ 0) : u0 r ∈ (Phi163 r).support := by
  have h : (Phi163 r).support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun h0 => hr (Phi163_eq_zero h0)
  simp only [u0, h, ↓reduceDIte]
  exact h.choose_spec

lemma u0_allBirth (r : R_163) : AllBirth (lvl163 (T r)) (u0 r) := by
  unfold u0
  split_ifs with h
  · have := Phi163_mem_allBirth (mem_T r)
    rw [wordsSat163, Finsupp.mem_supported] at this
    exact this h.choose_spec
  · intro l hl; exact absurd hl List.not_mem_nil

/-- The target word `u₀ r ++ [X_r]`. -/
noncomputable def tgt (r : R_163) : List Let163 := u0 r ++ [Xl r]

/-- The functional `φ_r z = Φ(z)(u₀ r ++ [X_r])`. -/
noncomputable def phi (r : R_163) : R_163 →ₗ[ZMod 2] ZMod 2 where
  toFun z := Phi163 z (tgt r)
  map_add' a b := by rw [Phi163_add, Finsupp.add_apply]
  map_smul' c a := by rw [Phi163_smul, Finsupp.smul_apply]; rfl

lemma phi_apply (r z : R_163) : phi r z = Phi163 z (tgt r) := rfl

/-- **(C2)** `φ_r (r X_r) = 1`. -/
lemma phi_self {r : R_163} (hr : r ≠ 0) : phi r (r * Xe r) = 1 := by
  rw [phi_apply, Phi163_mul_Xe (mem_T r) r (lvl_le_N r), tgt, cat163_e163_apply_append]
  have h := Finsupp.mem_support_iff.mp (u0_mem hr)
  generalize Phi163 r (u0 r) = c at h
  revert c; decide

/-- **(C3)** `φ_r` vanishes on words ending in another fresh `X_k`. -/
lemma phi_endsIn {r k : R_163} (hrk : k ≠ r) {w : R_163}
    (hw : Phi163 w ∈ wordsSat163 (EndsIn (Xl k))) : phi r w = 0 := by
  refine coeff_eq_zero_of_mem hw ?_
  rintro ⟨w', hw'⟩
  have := (List.append_inj' hw' rfl).2
  simp only [List.cons.injEq, and_true] at this
  exact hrk (Xl_injective this).symm

lemma Yl_notMem_tgt (r : R_163) : Yl r ∉ tgt r := by
  intro h
  rcases List.mem_append.mp h with h | h
  · have := u0_allBirth r _ h
    have := lvl_le_N r
    change N r + 1 ≤ lvl163 (T r) at *
    omega
  · rw [List.mem_singleton] at h; cases h

/-- The generators `Y_m m X_m` of `L₀`. -/
noncomputable def gen (m : R_163) : R_163 := Ye m * m * Xe m

/-- **(C4)** `φ_r` vanishes on `R · Y_m m X_m`. -/
lemma phi_gen (r z m : R_163) : phi r (z * gen m) = 0 := by
  by_cases hm : m = r
  · subst hm
    refine coeff_eq_zero_of_mem (P := (Yl m ∈ ·)) ?_ (Yl_notMem_tgt m)
    rw [gen, mul_assoc, Phi163_mul]
    refine rho163_mem_wordsSat163_of_forall
      (fun u q hq => act163_mem_contains (Yl_not_g m) u q hq) z ?_
    refine wordsSat163_mono ?_ (Phi163_vy_mul_mem_head _ _)
    rintro _ ⟨t, rfl⟩
    exact List.mem_cons_self
  · refine phi_endsIn hm ?_
    rw [gen, show z * (Ye m * m * Xe m) = (z * Ye m * m) * Xe m by simp only [mul_assoc]]
    refine Phi163_mul_mem_endsIn (Xl_not_g m) _ ?_
    rw [Phi163_Xe]
    exact e163_mem_wordsSat163 ⟨[], rfl⟩

/-- **(C5)** `φ_r (y_S z) = 0` when `Y_r ∈ S`. -/
lemma phi_vy_mul (r : R_163) {m : ℕ} {S : Finset (Sig163 m)} (hS : inS163 m S (Yl r))
    (z : R_163) : phi r (v163 (vy S) * z) = 0 := by
  refine coeff_eq_zero_of_mem (Phi163_vy_mul_mem_head S z) ?_
  rintro ⟨t, ht⟩
  obtain ⟨s, -, hs⟩ := hS
  have hb := birth_canonSig163_le m s
  rw [hs] at hb
  change N r + 1 ≤ m at hb
  unfold tgt at ht
  cases hu : u0 r with
  | nil =>
      rw [hu] at ht
      simp [Xl] at ht
  | cons h t' =>
      rw [hu, List.cons_append, List.cons.injEq] at ht
      have h1 := u0_allBirth r h (by rw [hu]; exact List.mem_cons_self)
      rw [ht.1] at h1
      have := lvl_le_N r
      change m + 1 ≤ lvl163 (T r) at h1
      omega

/-! ### The twisted module `V = R/L₀ × 𝔽₂` -/

/-- `L₀ = ∑ R · Y_m m X_m`, a left ideal. -/
noncomputable def L0 : Submodule R_163 R_163 := Submodule.span R_163 (Set.range gen)

lemma phi_L0 (r : R_163) {x : R_163} (hx : x ∈ L0) (z : R_163) : phi r (z * x) = 0 := by
  induction hx using Submodule.span_induction generalizing z with
  | mem x hx => obtain ⟨m, rfl⟩ := hx; exact phi_gen r z m
  | zero => rw [mul_zero, map_zero]
  | add x y _ _ hx hy => rw [mul_add, map_add, hx, hy, add_zero]
  | smul a x _ hx => rw [smul_eq_mul, ← mul_assoc]; exact hx _

/-- `L₀` as an `𝔽₂`-subspace. -/
noncomputable abbrev LZ : Submodule (ZMod 2) R_163 := L0.restrictScalars (ZMod 2)

/-- `R / L₀`. -/
abbrev Q : Type := R_163 ⧸ LZ

/-- The class of `z` in `R / L₀`. -/
local notation "mkQ" => Submodule.Quotient.mk (p := LZ)

/-- Left multiplication on `R / L₀`. -/
noncomputable def lmulQ (a : R_163) : Q →ₗ[ZMod 2] Q :=
  LZ.mapQ LZ (LinearMap.mulLeft (ZMod 2) a) (fun _ hx => L0.smul_mem a hx)

@[simp] lemma lmulQ_mk (a z : R_163) : lmulQ a (mkQ z) = mkQ (a * z) := rfl

lemma lmulQ_lmulQ (a b : R_163) (q : Q) : lmulQ a (lmulQ b q) = lmulQ (a * b) q := by
  induction q using Submodule.Quotient.induction_on with
  | H z => simp [mul_assoc]

lemma lmulQ_add (a b : R_163) (q : Q) : lmulQ (a + b) q = lmulQ a q + lmulQ b q := by
  induction q using Submodule.Quotient.induction_on with
  | H z => simp only [lmulQ_mk, add_mul, Submodule.Quotient.mk_add]

lemma lmulQ_zero (q : Q) : lmulQ 0 q = 0 := by
  induction q using Submodule.Quotient.induction_on with
  | H z => simp only [lmulQ_mk, zero_mul, Submodule.Quotient.mk_zero]

/-- `φ_r` on `R / L₀`. -/
noncomputable def phiQ (r : R_163) : Q →ₗ[ZMod 2] ZMod 2 :=
  LZ.liftQ (phi r) (fun x hx => by
    rw [LinearMap.mem_ker]
    simpa using phi_L0 r hx 1)

@[simp] lemma phiQ_mk (r z : R_163) : phiQ r (mkQ z) = phi r z := rfl

/-- The module `V = R/L₀ × 𝔽₂`. -/
abbrev V : Type := Q × ZMod 2

open Classical in
/-- The twist `t ↦ t X̄_r` of a fresh letter `X_r`. -/
noncomputable def betaQ (l : Let163) : Q := if ∃ r, l = Xl r then mkQ (rep163 l) else 0

open Classical in
/-- The twist `z̄ ↦ φ_r z` of a fresh letter `Y_r`. -/
noncomputable def psiQ (l : Let163) : Q →ₗ[ZMod 2] ZMod 2 :=
  if h : ∃ r, l = Yl r then phiQ h.choose else 0

lemma betaQ_Xl (r : R_163) : betaQ (Xl r) = mkQ (Xe r) := by
  simp only [betaQ, show ∃ r', Xl r = Xl r' from ⟨r, rfl⟩, ↓reduceIte]
  rfl

lemma psiQ_Yl (r : R_163) : psiQ (Yl r) = phiQ r := by
  have h : ∃ r', Yl r = Yl r' := ⟨r, rfl⟩
  simp only [psiQ, h, ↓reduceDIte]
  exact congrArg phiQ (Yl_injective h.choose_spec).symm

/-- The action of a letter on `V`. -/
noncomputable def actV (l : Let163) : Module.End (ZMod 2) V :=
  LinearMap.prod (lmulQ (rep163 l) ∘ₗ LinearMap.fst (ZMod 2) Q (ZMod 2) +
      LinearMap.toSpanSingleton (ZMod 2) Q (betaQ l) ∘ₗ LinearMap.snd (ZMod 2) Q (ZMod 2))
    (psiQ l ∘ₗ LinearMap.fst (ZMod 2) Q (ZMod 2))

lemma actV_apply (l : Let163) (p : V) :
    actV l p = (lmulQ (rep163 l) p.1 + p.2 • betaQ l, psiQ l p.1) := rfl

/-- An untwisted letter. -/
noncomputable def plainV (a : R_163) : Module.End (ZMod 2) V := LinearMap.prodMap (lmulQ a) 0

lemma plainV_apply (a : R_163) (p : V) : plainV a p = (lmulQ a p.1, 0) := rfl

/-- `plainV` as an additive map. -/
noncomputable def plainH : R_163 →+ Module.End (ZMod 2) V where
  toFun := plainV
  map_zero' := LinearMap.ext fun p => by
    rw [plainV_apply, lmulQ_zero, LinearMap.zero_apply]; rfl
  map_add' a b := LinearMap.ext fun p => by
    rw [LinearMap.add_apply, plainV_apply, plainV_apply, plainV_apply, lmulQ_add, Prod.mk_add_mk,
      add_zero]

lemma plainH_apply (a : R_163) (p : V) : plainH a p = (lmulQ a p.1, 0) := rfl

lemma plainH_mul (a b : R_163) : plainH a * plainH b = plainH (a * b) :=
  LinearMap.ext fun p => by
    rw [mul_apply_eq_comp, plainH_apply, plainH_apply, plainH_apply, lmulQ_lmulQ]

lemma actV_eq_plainH {l : Let163} (hx : ¬ ∃ r, l = Xl r) (hy : ¬ ∃ r, l = Yl r) :
    actV l = plainH (rep163 l) :=
  LinearMap.ext fun p => by
    simp only [actV_apply, plainH_apply, betaQ, hx, psiQ, hy, ↓reduceIte, ↓reduceDIte,
      smul_zero, add_zero, LinearMap.zero_apply]

/-- `(L1)` -/
lemma actV_mul_plainH {l : Let163} (hy : ¬ ∃ r, l = Yl r) (a : R_163) :
    actV l * plainH a = plainH (rep163 l * a) :=
  LinearMap.ext fun p => by
    simp only [mul_apply_eq_comp, plainH_apply, actV_apply, psiQ, hy, ↓reduceDIte,
      zero_smul, add_zero, lmulQ_lmulQ, LinearMap.zero_apply]

/-- `(L3)` -/
lemma plainH_mul_actV {l : Let163} {a : R_163} (h : a * rep163 l = 0) :
    plainH a * actV l = 0 := by
  have hβ : lmulQ a (betaQ l) = 0 := by
    unfold betaQ
    split_ifs
    · rw [lmulQ_mk, h, Submodule.Quotient.mk_zero]
    · exact map_zero _
  refine LinearMap.ext fun p => ?_
  rw [mul_apply_eq_comp, plainH_apply, actV_apply, map_add, map_smul, hβ, smul_zero,
    add_zero, lmulQ_lmulQ, h, lmulQ_zero, LinearMap.zero_apply]
  rfl

/-- `(L4)` -/
lemma actV_mul_plainH_eq_zero {l : Let163} {a : R_163} (h : rep163 l * a = 0)
    (hψ : ∀ r, l = Yl r → ∀ z, phi r (a * z) = 0) : actV l * plainH a = 0 := by
  refine LinearMap.ext fun p => ?_
  obtain ⟨q, t⟩ := p
  induction q using Submodule.Quotient.induction_on with
  | H z =>
      rw [mul_apply_eq_comp, plainH_apply, actV_apply, zero_smul, add_zero, lmulQ_lmulQ, h,
        lmulQ_zero, LinearMap.zero_apply]
      refine Prod.ext rfl ?_
      change psiQ l (lmulQ a (mkQ z)) = 0
      rw [lmulQ_mk]
      unfold psiQ
      split_ifs with hY
      · exact hψ _ hY.choose_spec z
      · rfl

lemma not_isX_g (v : Gen163) : ¬ ∃ r, Let163.g v = Xl r := by rintro ⟨r, h⟩; cases h
lemma not_isY_g (v : Gen163) : ¬ ∃ r, Let163.g v = Yl r := by rintro ⟨r, h⟩; cases h
lemma not_isY_x {m : ℕ} (S : Finset (Sig163 m)) : ¬ ∃ r, Let163.x m S = Yl r := by
  rintro ⟨r, h⟩; cases h
lemma not_isX_y {m : ℕ} (S : Finset (Sig163 m)) : ¬ ∃ r, Let163.y m S = Xl r := by
  rintro ⟨r, h⟩; cases h

lemma not_isX_x_of_mem {m : ℕ} {S : Finset (Sig163 m)} {s : Sig163 m} (hs : s ∈ S) :
    ¬ ∃ r, Let163.x m S = Xl r := by
  rintro ⟨r, h⟩
  simp only [Xl, Let163.x.injEq] at h
  obtain ⟨rfl, h⟩ := h
  rw [eq_of_heq h] at hs
  exact Finset.notMem_empty s hs

lemma not_isY_y_of_mem {m : ℕ} {S : Finset (Sig163 m)} {s : Sig163 m} (hs : s ∈ S) :
    ¬ ∃ r, Let163.y m S = Yl r := by
  rintro ⟨r, h⟩
  simp only [Yl, Let163.y.injEq] at h
  obtain ⟨rfl, h⟩ := h
  rw [eq_of_heq h] at hs
  exact Finset.notMem_empty s hs

lemma actV_g (v : Gen163) : actV (.g v) = plainH (v163 ⟨0, v⟩) :=
  actV_eq_plainH (not_isX_g v) (not_isY_g v)

lemma actV_a (i : ℕ) : actV (LA163 i) = plainH (v163 (va i)) := actV_g _
lemma actV_b (i : ℕ) : actV (LB163 i) = plainH (v163 (vb i)) := actV_g _
lemma actV_c (i : ℕ) : actV (LC163 i) = plainH (v163 (vc i)) := actV_g _
lemma actV_d (i : ℕ) : actV (LD163 i) = plainH (v163 (vd i)) := actV_g _

/-- The twisted representation of `R₁₆₃` on `V`. -/
noncomputable def rhoV : R_163 →ₐ[ZMod 2] Module.End (ZMod 2) V :=
  RingQuot.liftAlgHom (ZMod 2) ⟨FreeAlgebra.lift (ZMod 2) (fun v => actV (canon163 v)), by
    intro p q h
    induction h with
    | tower n v => simp only [g163, FreeAlgebra.lift_ι_apply]; rfl
    | ac n =>
        have key : ∑ p ∈ Finset.antidiagonal n, v163 (va p.1) * v163 (vc p.2) = 0 := by
          simpa only [map_sum, map_mul, map_zero] using mk163_rel (Rel163.ac n)
        simp only [map_sum, map_mul, g163, FreeAlgebra.lift_ι_apply, map_zero, canon163_va,
          canon163_vc, actV_a, actV_c, plainH_mul]
        simp only [← map_sum, key, map_zero]
    | adbc n =>
        have key : ∑ p ∈ Finset.antidiagonal n,
            (v163 (va p.1) * v163 (vd p.2) + v163 (vb p.1) * v163 (vc p.2)) = 0 := by
          simpa only [map_sum, map_add, map_mul, map_zero] using mk163_rel (Rel163.adbc n)
        simp only [map_sum, map_mul, map_add, g163, FreeAlgebra.lift_ι_apply, map_zero,
          canon163_va, canon163_vb, canon163_vc, canon163_vd, actV_a, actV_b, actV_c, actV_d,
          plainH_mul]
        simp only [← map_add, ← map_sum, key, map_zero]
    | bd n =>
        have key : ∑ p ∈ Finset.antidiagonal n, v163 (vb p.1) * v163 (vd p.2) = 0 := by
          simpa only [map_sum, map_mul, map_zero] using mk163_rel (Rel163.bd n)
        simp only [map_sum, map_mul, g163, FreeAlgebra.lift_ι_apply, map_zero, canon163_vb,
          canon163_vd, actV_b, actV_d, plainH_mul]
        simp only [← map_sum, key, map_zero]
    | xa S j =>
        have key : v163 (vx S) * v163 (va j) = 0 := by
          simpa only [map_mul, map_zero] using mk163_rel (Rel163.xa S j)
        simp only [map_mul, g163, FreeAlgebra.lift_ι_apply, map_zero, canon163_vx, canon163_va,
          actV_a, actV_mul_plainH (not_isY_x S)]
        exact (congrArg plainH key).trans (map_zero _)
    | xb S j =>
        have key : v163 (vx S) * v163 (vb j) = 0 := by
          simpa only [map_mul, map_zero] using mk163_rel (Rel163.xb S j)
        simp only [map_mul, g163, FreeAlgebra.lift_ι_apply, map_zero, canon163_vx, canon163_vb,
          actV_b, actV_mul_plainH (not_isY_x S)]
        exact (congrArg plainH key).trans (map_zero _)
    | cy S j =>
        have key : v163 (vc j) * v163 (vy S) = 0 := by
          simpa only [map_mul, map_zero] using mk163_rel (Rel163.cy S j)
        simp only [map_mul, g163, FreeAlgebra.lift_ι_apply, map_zero, canon163_vc, canon163_vy,
          actV_c]
        exact plainH_mul_actV key
    | dy S j =>
        have key : v163 (vd j) * v163 (vy S) = 0 := by
          simpa only [map_mul, map_zero] using mk163_rel (Rel163.dy S j)
        simp only [map_mul, g163, FreeAlgebra.lift_ι_apply, map_zero, canon163_vd, canon163_vy,
          actV_d]
        exact plainH_mul_actV key
    | @xs n S s hs =>
        have key : v163 (vx S) * v163 ⟨n, s⟩ = 0 := by
          simpa only [map_mul, map_zero] using mk163_rel (Rel163.xs S s hs)
        simp only [map_mul, g163, FreeAlgebra.lift_ι_apply, map_zero, canon163_vx]
        rw [actV_eq_plainH (not_isX_x_of_mem hs) (not_isY_x S)]
        refine plainH_mul_actV ?_
        change v163 (vx S) * rep163 (canonSig163 n s) = 0
        rw [rep163_canonSig, key]
    | @sy n S s hs =>
        have key : v163 ⟨n, s⟩ * v163 (vy S) = 0 := by
          simpa only [map_mul, map_zero] using mk163_rel (Rel163.sy S s hs)
        simp only [map_mul, g163, FreeAlgebra.lift_ι_apply, map_zero, canon163_vy]
        rw [actV_eq_plainH (not_isX_y S) (not_isY_y_of_mem hs)]
        refine actV_mul_plainH_eq_zero ?_ fun r hr z => phi_vy_mul r ⟨s, hs, hr⟩ z
        change rep163 (canonSig163 n s) * v163 (vy S) = 0
        rw [rep163_canonSig, key]⟩

lemma rhoV_v163 (v : Var163) : rhoV (v163 v) = actV (canon163 v) := by
  rw [v163_def, rhoV, mk163, RingQuot.liftAlgHom_mkAlgHom_apply, g163,
    FreeAlgebra.lift_ι_apply]

/-- **(D4)** Elements of `adj163 (T k)` act regularly on classes of words ending in `X_k`. -/
lemma rhoV_regular {k r : R_163} (hr : r ∈ adj163 (T k)) (w : R_163)
    (hw : Phi163 w ∈ wordsSat163 (EndsIn (Xl k))) :
    rhoV r (mkQ w, 0) = (mkQ (r * w), 0) := by
  let S : Subalgebra (ZMod 2) R_163 :=
    { carrier := {r | ∀ w, Phi163 w ∈ wordsSat163 (EndsIn (Xl k)) →
        rhoV r (mkQ w, 0) = (mkQ (r * w), 0)}
      mul_mem' := fun {a b} ha hb w hw => by
        rw [map_mul, mul_apply_eq_comp, hb w hw,
          ha _ (Phi163_mul_mem_endsIn (Xl_not_g k) b hw), mul_assoc]
      one_mem' := fun w _ => by rw [map_one, one_apply_eq_self, one_mul]
      add_mem' := fun {a b} ha hb w hw => by
        rw [map_add, LinearMap.add_apply, ha w hw, hb w hw, add_mul, Submodule.Quotient.mk_add,
          Prod.mk_add_mk, add_zero]
      zero_mem' := fun w _ => by
        rw [map_zero, LinearMap.zero_apply, zero_mul, Submodule.Quotient.mk_zero]; rfl
      algebraMap_mem' := fun c w _ => by
        rw [AlgHom.commutes, Module.algebraMap_end_apply, Prod.smul_mk, smul_zero,
          ← Algebra.smul_def, Submodule.Quotient.mk_smul] }
  have hle : adj163 (T k) ≤ S := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨v, hv, rfl⟩ w hw
    rw [rhoV_v163, actV_apply, zero_smul, add_zero]
    refine Prod.ext ?_ ?_
    · change lmulQ (rep163 (canon163 v)) (mkQ w) = mkQ (v163 v * w)
      rw [lmulQ_mk, rep163_canon]
    · change psiQ (canon163 v) (mkQ w) = 0
      unfold psiQ
      split_ifs with hY
      · refine phi_endsIn (fun hk => ?_) hw
        have hb := (birth_canon163_le v).trans
          ((Finset.le_sup (f := Sigma.fst) (by simpa using hv)).trans (lvl_le_N k))
        rw [hY.choose_spec, ← hk] at hb
        change N k + 1 ≤ N k at hb
        omega
      · rfl
  exact hle hr w hw

/-- **(D5)** `Y_r · r · X_r` fixes `v₀ = (0, 1)`. -/
lemma rhoV_fix {r : R_163} (hr : r ≠ 0) :
    rhoV (Ye r * r * Xe r) ((0, 1) : V) = (0, 1) := by
  have h1 : rhoV (Xe r) ((0, 1) : V) = (mkQ (Xe r), 0) := by
    rw [Xe, rhoV_v163, canon163_vx, actV_apply]
    change (lmulQ _ 0 + (1 : ZMod 2) • betaQ (Xl r), psiQ (Xl r) 0) = _
    rw [map_zero, map_zero, one_smul, zero_add, betaQ_Xl]
    rfl
  have h2 := rhoV_regular (mem_T r) (Xe r) (by
    rw [Phi163_Xe]; exact e163_mem_wordsSat163 ⟨[], rfl⟩)
  rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, h1, h2, Ye, rhoV_v163,
    canon163_vy, actV_apply]
  change (lmulQ _ (mkQ (r * Xe r)) + (0 : ZMod 2) • betaQ (Yl r), psiQ (Yl r) (mkQ (r * Xe r)))
    = _
  rw [zero_smul, add_zero, lmulQ_mk, psiQ_Yl, phiQ_mk, phi_self hr]
  refine Prod.ext ?_ rfl
  refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
  change _ ∈ L0
  rw [← mul_assoc]
  exact Submodule.subset_span ⟨r, rfl⟩

end R_163

/-- **`RING_000163` is left primitive** (`PROP_000074`). -/
@[dart_ring_property]
theorem P_74_left_R_163 : P_74.left R_163 :=
  PrimitiveFixedVector.P_74_left_of_fixed (K := ZMod 2) R_163.rhoV.toRingHom
    ((0, 1) : R_163.V) (fun h => absurd (congrArg Prod.snd h) (by decide))
    fun _ hr => ⟨_, _, R_163.rhoV_fix hr⟩

end DartLean
