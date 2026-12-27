module

public import DartLean.Slop.FreeAlgebra.FreeAlgebraFir
public import DartLean.Slop.Divisibility.ACCPChain
public import DartLean.Slop.RingProperties.P_88.Def
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Algebra.Field.ZMod
public import DartLean.Slop.Framework.ZMod
public import Mathlib.Data.List.DropRight

@[expose] public section

/-! # ACC on principal left ideals is not matrix-invariant (Nielsen's ring, cheap route)

P. P. Nielsen, *The behavior of ascending chain conditions on submodules of bounded finite
generation in direct sums*, Israel J. Math. **215** (2016) 339–347, constructs an `𝔽₂`-algebra with right
pan-acc whose free module of rank 2 fails 1-acc.  We only need the `n = 1` half (ACCP), and we
mirror everything to the left, since `P_88` is ACC on principal *left* ideals.

**No diamond lemma.**  Nielsen presents `R` by generators and relations and analyses it with a
Bergman normal form.  Here the normal form is *built in*: `R` is the trivial extension
`Rn = S ⋉ V` with

* `S = 𝔽₂⟨r, v_p (p ⊆ ℤ finite)⟩` the free algebra (`FA`), and
* `V` the `𝔽₂`-vector space on basis vectors `(i, w)`, `i ∈ ℤ`, `w` a word (`(i, [])` is the letter
  `aᵢ`), with `S` acting on the left by "prepend the letter" except on the `aᵢ`, where
  `r·aᵢ = aᵢ₋₁` and `v_p·a_{max p} = a_{max p + 1} + ∑_{k ∈ p, k < max p} (k, [v_p])`
  (so `v_p·∑_{k∈p} a_k = a_{max p + 1}` in characteristic 2);
  `S` acts on the right of `V` through the augmentation, and `V² = 0`.

This is a variant of Nielsen's ring: mirrored, with the `aᵢ` indexed by `ℤ` instead of `ℕ` (which
removes his `r`-prefix bookkeeping), and with `V` a free-on-tails module that is larger than his
`a₀S` (basis vectors such as `(i, [r])` are not in `S·a₀`).  None of this matters for the
argument, which is Nielsen's §4 (`n = 1`) and §5 verbatim.

* **ACCP (`wellFoundedGT_Rn`).**  The potential `μ (s, m)` — `(0, deg s)` if `s ≠ 0`,
  `(1, max word length in m)` if `s = 0 ≠ m`, `(2, 0)` if zero — drops strictly along every
  strict inclusion `R x ⊊ R x'`: degrees in `S` are additive (the weak algorithm,
  `FreeAlgebraFir.lean`), degrees on the tail part of `V` are additive (`dV_smul_ge`, since `S`
  acts freely on tails), a degree-0 multiplier is `1` and hence a unit, and any two nonzero
  combinations of the `aᵢ` generate the same cyclic submodule (`mem_span_of_pure`, Nielsen's
  `v_p` trick).
* **`M₂` fails ACCP (`not_wellFoundedGT_matrix`).**  The matrices `[[aₖ, aₖ₊₁], [0, 0]]` form a
  chain via `r`, strict because no `t ∈ S` sends `aₖ ↦ aₖ₊₁` and `aₖ₊₁ ↦ aₖ₊₂` simultaneously
  (`no_shift`, Nielsen §5): the longest `r`-free core of a word of `t` survives, for one of the two
  shifts, as a nonzero coefficient that `aₖ₊₁`/`aₖ₊₂` does not have.
-/

namespace DartLean

namespace NielsenACCP

open MonoidAlgebra

/-- The letters: `r` and one `v p` for every finite set `p ⊆ ℤ`. -/
inductive L
  | r
  | v (p : Finset ℤ)
  deriving DecidableEq

/-- The free algebra `𝔽₂⟨r, v_p⟩`. -/
abbrev S := FA (ZMod 2) L

/-- Basis index of the module: `(i, w)` stands for `w · aᵢ` (`w = []` is the letter `aᵢ`). -/
abbrev B := ℤ × List L

abbrev V := B →₀ ZMod 2

/-- `i` is the largest element of `p`. -/
def IsTop (p : Finset ℤ) (i : ℤ) : Prop := i ∈ p ∧ ∀ k ∈ p, k ≤ i

open Classical in
/-- The action of a letter on a basis vector. -/
noncomputable def img (x : L) (b : B) : V :=
  if b.2 = [] then
    match x with
    | .r => Finsupp.single (b.1 - 1, []) 1
    | .v p =>
      if IsTop p b.1 then
        (∑ k ∈ p.erase b.1, Finsupp.single (k, [L.v p]) 1) + Finsupp.single (b.1 + 1, []) 1
      else Finsupp.single (b.1, [L.v p]) 1
  else Finsupp.single (b.1, x :: b.2) 1

/-- A letter as a linear endomorphism of `V`. -/
noncomputable def ρ (x : L) : Module.End (ZMod 2) V := Finsupp.linearCombination (ZMod 2) (img x)

noncomputable def act : FreeMonoid L →* Module.End (ZMod 2) V := FreeMonoid.lift ρ

noncomputable def φ : S →ₐ[ZMod 2] Module.End (ZMod 2) V :=
  MonoidAlgebra.lift (ZMod 2) (Module.End (ZMod 2) V) (FreeMonoid L) act

noncomputable def epsOp : Sᵐᵒᵖ →+* ZMod 2 :=
  (FA.eps (K := ZMod 2) (σ := L)).toRingHom.fromOpposite (fun _ _ => Commute.all _ _)

noncomputable scoped instance instModuleS : Module S V := Module.compHom V φ.toRingHom

noncomputable scoped instance instModuleSop : Module Sᵐᵒᵖ V := Module.compHom V epsOp

theorem smul_def (s : S) (m : V) : s • m = φ s m := rfl

theorem op_smul_def (s : Sᵐᵒᵖ) (m : V) : s • m = epsOp s • m := rfl

scoped instance instSMulComm : SMulCommClass S Sᵐᵒᵖ V :=
  ⟨fun s t m => by rw [smul_def, smul_def, op_smul_def, op_smul_def, map_smul]⟩

/-- **Nielsen's ring** (mirrored to the left): the trivial extension `S ⋉ V`. -/
abbrev Rn := TrivSqZeroExt S V

/-- The letter `aᵢ`. -/
noncomputable def a (i : ℤ) : V := Finsupp.single (i, []) 1

noncomputable def gen (x : L) : S := MonoidAlgebra.single (FreeMonoid.of x) (1 : ZMod 2)

theorem gen_smul (x : L) (m : V) : gen x • m = ρ x m := by
  rw [smul_def, gen, φ, MonoidAlgebra.lift_single, one_smul, act, FreeMonoid.lift_eval_of]

theorem ρ_single (x : L) (b : B) (c : ZMod 2) :
    ρ x (Finsupp.single b c) = c • img x b := by
  simp [ρ]

theorem ρ_single_one (x : L) (b : B) : ρ x (Finsupp.single b 1) = img x b := by
  rw [ρ_single, one_smul]

/-- Words, as lists, acting on `V`. -/
noncomputable def wact (l : List L) : Module.End (ZMod 2) V := act (FreeMonoid.ofList l)

theorem wact_nil : wact [] = 1 := by simp [wact, FreeMonoid.ofList_nil]

theorem wact_cons (x : L) (l : List L) : wact (x :: l) = ρ x * wact l := by
  rw [wact, FreeMonoid.ofList_cons, map_mul, act, FreeMonoid.lift_eval_of]; rfl

theorem wact_append (l₁ l₂ : List L) : wact (l₁ ++ l₂) = wact l₁ * wact l₂ := by
  rw [wact, FreeMonoid.ofList_append, map_mul]; rfl

theorem act_eq_wact (u : FreeMonoid L) : act u = wact (FreeMonoid.toList u) := by
  rw [wact, FreeMonoid.ofList_toList]

theorem single_smul (u : FreeMonoid L) (m : V) :
    (MonoidAlgebra.single u (1 : ZMod 2) : S) • m = wact (FreeMonoid.toList u) m := by
  rw [smul_def, φ, MonoidAlgebra.lift_single, one_smul, act_eq_wact]

theorem smul_apply (t : S) (m : V) (β : B) :
    (t • m) β = ∑ u ∈ t.coeff.support, t.coeff u * wact (FreeMonoid.toList u) m β := by
  rw [smul_def, φ, MonoidAlgebra.lift_apply, Finsupp.sum, LinearMap.sum_apply,
    _root_.sum_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [LinearMap.smul_apply, _root_.smul_apply, smul_eq_mul, act_eq_wact]

/-! ### Supports -/

theorem img_nil_r (i : ℤ) : img .r (i, []) = a (i - 1) := by simp [img, a]

theorem img_nil_v_top {p : Finset ℤ} {i : ℤ} (h : IsTop p i) :
    img (.v p) (i, []) =
      (∑ k ∈ p.erase i, Finsupp.single (k, [L.v p]) 1) + a (i + 1) := by
  simp [img, h, a]

theorem img_nil_v_not_top {p : Finset ℤ} {i : ℤ} (h : ¬ IsTop p i) :
    img (.v p) (i, []) = Finsupp.single (i, [L.v p]) 1 := by
  simp [img, h]

theorem img_cons (x : L) (i : ℤ) {w : List L} (hw : w ≠ []) :
    img x (i, w) = Finsupp.single (i, x :: w) 1 := by
  simp [img, hw]

theorem mem_support_img {x : L} {b b' : B} (h : b' ∈ (img x b).support) :
    b'.2.length < b.2.length + 1 ∨ (b'.2 = x :: b.2 ∧ b'.1 ≤ b.1) := by
  classical
  obtain ⟨i, w⟩ := b
  rcases eq_or_ne w [] with rfl | hw
  · cases x with
    | r =>
      rw [img_nil_r, a, Finsupp.support_single _ one_ne_zero,
        Finset.mem_singleton] at h
      subst h; left; simp
    | v p =>
      by_cases ht : IsTop p i
      · rw [img_nil_v_top ht] at h
        rcases Finset.mem_union.mp (Finsupp.support_add h) with h | h
        · obtain ⟨k, hk, hk'⟩ := Finset.mem_biUnion.mp
            (Finsupp.support_finsetSum h)
          rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hk'
          subst hk'
          right
          exact ⟨rfl, ht.2 k (Finset.mem_of_mem_erase hk)⟩
        · rw [a, Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at h
          subst h; left; simp
      · rw [img_nil_v_not_top ht, Finsupp.support_single _ one_ne_zero,
          Finset.mem_singleton] at h
        subst h; right; exact ⟨rfl, le_rfl⟩
  · rw [img_cons x i hw, Finsupp.support_single _ one_ne_zero,
      Finset.mem_singleton] at h
    subst h; right; exact ⟨rfl, le_rfl⟩

theorem mem_support_ρ {x : L} {m : V} {b' : B} (h : b' ∈ (ρ x m).support) :
    ∃ b ∈ m.support, b' ∈ (img x b).support := by
  classical
  rw [ρ, Finsupp.linearCombination_apply] at h
  obtain ⟨b, hb, hb'⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum h)
  exact ⟨b, hb, Finsupp.support_smul hb'⟩

/-- Along a word `l`, `aᵢ` only reaches basis vectors that are shorter than `l`, or are
`(i', l)` with `i' ≤ i`. -/
theorem mem_support_wact_a (l : List L) (i : ℤ) :
    ∀ b ∈ (wact l (a i)).support, b.2.length < l.length ∨ (b.2 = l ∧ b.1 ≤ i) := by
  induction l with
  | nil =>
    intro b hb
    rw [wact_nil, one_apply_eq_self, a, Finsupp.support_single _ one_ne_zero,
      Finset.mem_singleton] at hb
    subst hb; right; exact ⟨rfl, le_rfl⟩
  | cons x l ih =>
    intro b' hb'
    rw [wact_cons, mul_apply_eq_comp] at hb'
    obtain ⟨b, hb, hb'⟩ := mem_support_ρ hb'
    rcases mem_support_img hb' with h | ⟨h1, h2⟩
    · rcases ih b hb with h' | ⟨h', -⟩
      · left; simp only [List.length_cons]; omega
      · left; simp only [List.length_cons]; rw [← h']; omega
    · rcases ih b hb with h' | ⟨h', h''⟩
      · left; simp only [List.length_cons, h1]; omega
      · right; exact ⟨by rw [h1, h'], h2.trans h''⟩

theorem wact_tail (l : List L) (i : ℤ) {w : List L} (hw : w ≠ []) :
    wact l (Finsupp.single (i, w) 1) = Finsupp.single (i, l ++ w) 1 := by
  induction l with
  | nil => rw [wact_nil, one_apply_eq_self, List.nil_append]
  | cons x l ih =>
    rw [wact_cons, mul_apply_eq_comp, ih, ρ_single_one, img_cons x i (by simp [hw]),
      List.cons_append]

theorem wact_replicate_r (j : ℕ) (i : ℤ) : wact (List.replicate j .r) (a i) = a (i - j) := by
  induction j with
  | zero => simp [wact_nil]
  | succ j ih =>
    rw [List.replicate_succ, wact_cons, mul_apply_eq_comp, ih, a, ρ_single_one, img_nil_r]
    congr 1; push_cast; ring

theorem wact_apply_eq_sum (l : List L) (m : V) (β : B) :
    wact l m β = ∑ b ∈ m.support, m b * wact l (Finsupp.single b 1) β := by
  classical
  conv_lhs => rw [← Finsupp.sum_single m]
  rw [Finsupp.sum, map_sum, _root_.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finsupp.smul_single_one, map_smul, _root_.smul_apply, smul_eq_mul]

/-! ### The degree argument on the tail part -/

/-- The top-length word of `t` applied to a top-length tail basis vector of `m` survives. -/
theorem smul_apply_long (t : S) (m : V) {u : FreeMonoid L} (hu : u ∈ t.coeff.support)
    (humax : ∀ u' ∈ t.coeff.support, u'.toList.length ≤ u.toList.length)
    {i : ℤ} {w : List L} (hw : w ≠ []) (hb : (i, w) ∈ m.support)
    (hbmax : ∀ b ∈ m.support, b.2.length ≤ w.length) :
    (t • m) (i, FreeMonoid.toList u ++ w) ≠ 0 := by
  classical
  have key : ∀ u' ∈ t.coeff.support, ∀ b ∈ m.support,
      wact (FreeMonoid.toList u') (Finsupp.single b 1) (i, FreeMonoid.toList u ++ w) =
        if u' = u ∧ b = (i, w) then 1 else 0 := by
    intro u' hu' b hb'
    have hl : (FreeMonoid.toList u').length ≤ (FreeMonoid.toList u).length := humax u' hu'
    obtain ⟨k, w'⟩ := b
    rcases eq_or_ne w' [] with rfl | hw'
    · rw [ite_eq_right (by rintro ⟨-, h⟩; exact hw (congrArg Prod.snd h).symm)]
      by_contra hne
      have hmem := mem_support_wact_a (FreeMonoid.toList u') k _
        (Finsupp.mem_support_iff.mpr hne)
      have hwl : 0 < w.length := List.length_pos_iff.mpr hw
      rcases hmem with h | ⟨h, -⟩
      · simp only [List.length_append] at h; omega
      · have := congrArg List.length h
        simp only [List.length_append] at this; omega
    · rw [wact_tail _ _ hw', Finsupp.single_apply]
      have hw'l : w'.length ≤ w.length := hbmax _ hb'
      by_cases h : (k, FreeMonoid.toList u' ++ w') = (i, FreeMonoid.toList u ++ w)
      · rw [ite_eq_left h.symm]
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        have hlen := congrArg List.length h2
        simp only [List.length_append] at hlen
        obtain ⟨h3, h4⟩ := List.append_inj h2 (by omega)
        rw [ite_eq_left ⟨FreeMonoid.ext h3, by rw [h1, h4]⟩]
      · rw [ite_eq_right (fun heq => h heq.symm), ite_eq_right]
        rintro ⟨rfl, hb⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb
        exact h rfl
  rw [smul_apply, Finset.sum_eq_single u]
  · rw [wact_apply_eq_sum, Finset.sum_eq_single (i, w)]
    · rw [key u hu _ hb, ite_eq_left ⟨rfl, rfl⟩, mul_one]
      exact mul_ne_zero (Finsupp.mem_support_iff.mp hu) (Finsupp.mem_support_iff.mp hb)
    · intro b hb' hne
      rw [key u hu b hb', ite_eq_right (fun h => hne h.2), mul_zero]
    · intro h; exact absurd hb h
  · intro u' hu' hne
    rw [wact_apply_eq_sum, Finset.sum_eq_zero, mul_zero]
    intro b hb'
    rw [key u' hu' b hb', ite_eq_right (fun h => hne h.1), mul_zero]
  · intro h; exact absurd hu h

/-- Largest word length occurring in a tail vector. -/
noncomputable def dV (m : V) : ℕ := m.support.sup fun b => b.2.length

/-- Degree of an element of the free algebra. -/
noncomputable def nd (t : S) : ℕ := t.coeff.support.sup fun w : FreeMonoid L => w.toList.length

theorem dV_smul_ge {t : S} (ht : t ≠ 0) {m : V} (hm : 1 ≤ dV m) :
    nd t + dV m ≤ dV (t • m) := by
  classical
  obtain ⟨u, hu, humax⟩ := Finset.exists_max_image t.coeff.support
    (fun w : FreeMonoid L => w.toList.length)
    (FA.support_nonempty ht)
  have hmne : m.support.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [dV, h] at hm
  obtain ⟨b, hb, hbmax⟩ := Finset.exists_max_image m.support (fun b => b.2.length) hmne
  have hnd : nd t = u.toList.length := le_antisymm (Finset.sup_le humax) (Finset.le_sup (f := fun w : FreeMonoid L => w.toList.length) hu)
  have hdv : dV m = b.2.length :=
    le_antisymm (Finset.sup_le hbmax) (Finset.le_sup (f := fun b : B => b.2.length) hb)
  have hw : b.2 ≠ [] := by
    intro h; rw [hdv, h] at hm; simp at hm
  have hne := smul_apply_long t m hu humax hw (by simpa using hb) hbmax
  calc nd t + dV m = (b.1, FreeMonoid.toList u ++ b.2).2.length := by
        simp [hnd, hdv]
    _ ≤ dV (t • m) := Finset.le_sup (f := fun b : B => b.2.length)
        (Finsupp.mem_support_iff.mpr hne)

/-! ### The letters `aᵢ` -/

theorem gen_r_smul_a (i : ℤ) : gen .r • a i = a (i - 1) := by
  rw [gen_smul, a, ρ_single_one, img_nil_r]

theorem gen_v_smul_a (i : ℤ) : gen (.v {i}) • a i = a (i + 1) := by
  rw [gen_smul, a, ρ_single_one, img_nil_v_top ⟨Finset.mem_singleton_self i,
    fun k hk => (Finset.mem_singleton.mp hk).le⟩]
  simp

theorem a_mem_span_add (i d : ℤ) : a (i + d) ∈ Submodule.span S {a i} := by
  induction d using Int.induction_on with
  | zero => simp [Submodule.mem_span_singleton_self (a i)]
  | succ n ih =>
    have := Submodule.smul_mem _ (gen (.v {i + n})) ih
    rw [← add_assoc]
    rwa [gen_v_smul_a] at this
  | pred n ih =>
    have := Submodule.smul_mem _ (gen .r) ih
    rw [← add_sub_assoc]
    rwa [gen_r_smul_a] at this

theorem a_mem_span (i j : ℤ) : a j ∈ Submodule.span S {a i} := by
  simpa using a_mem_span_add i (j - i)

theorem pure_eq_sum {m : V} (hm : ∀ b ∈ m.support, b.2 = []) :
    m = ∑ k ∈ m.support.image Prod.fst, a k := by
  classical
  ext ⟨i, w⟩
  rw [_root_.sum_apply]
  simp only [a, Finsupp.single_apply, Prod.mk.injEq]
  rcases eq_or_ne w [] with rfl | hw
  · simp only [and_true]
    rw [Finset.sum_ite_eq (m.support.image Prod.fst) i (fun _ => (1 : ZMod 2))]
    by_cases hi : (i, ([] : List L)) ∈ m.support
    · rw [ite_eq_left (Finset.mem_image.mpr ⟨_, hi, rfl⟩)]
      exact zmod2_eq_one (Finsupp.mem_support_iff.mp hi)
    · rw [ite_eq_right]
      · exact Finsupp.notMem_support_iff.mp hi
      · rintro h
        obtain ⟨⟨k, w'⟩, hk, rfl⟩ := Finset.mem_image.mp h
        have := hm _ hk
        simp only at this
        subst this
        exact hi hk
  · rw [Finset.sum_eq_zero (fun k _ => ite_eq_right (fun h => hw h.2))]
    exact Finsupp.notMem_support_iff.mp (fun h => hw (hm _ h))

theorem v_smul_sum {P : Finset ℤ} (hP : P.Nonempty) :
    gen (.v P) • ∑ k ∈ P, a k = a (P.max' hP + 1) := by
  classical
  rw [gen_smul, map_sum]
  simp_rw [a, ρ_single_one]
  have htop : IsTop P (P.max' hP) := ⟨Finset.max'_mem P hP, fun k hk => Finset.le_max' P k hk⟩
  rw [← Finset.add_sum_erase P _ (Finset.max'_mem P hP), img_nil_v_top htop]
  have hrest : ∑ k ∈ P.erase (P.max' hP), img (.v P) (k, []) =
      ∑ k ∈ P.erase (P.max' hP), Finsupp.single (k, [L.v P]) (1 : ZMod 2) := by
    refine Finset.sum_congr rfl fun k hk => img_nil_v_not_top fun ht => ?_
    exact Finset.ne_of_mem_erase hk
      (le_antisymm (Finset.le_max' P k ht.1) (ht.2 _ (Finset.max'_mem P hP)))
  rw [hrest, add_right_comm, ← two_smul (ZMod 2), show (2 : ZMod 2) = 0 from rfl, zero_smul,
    zero_add, a]

/-- Any two nonzero "pure" vectors (combinations of the `aᵢ`) generate the same cyclic
submodule. -/
theorem mem_span_of_pure {m m' : V} (hm0 : m ≠ 0) (hm : ∀ b ∈ m.support, b.2 = [])
    (hm' : ∀ b ∈ m'.support, b.2 = []) : m' ∈ Submodule.span S {m} := by
  classical
  have hP : (m.support.image Prod.fst).Nonempty :=
    (Finsupp.support_nonempty_iff.mpr hm0).image _
  have h1 : a (((m.support.image Prod.fst).max' hP) + 1) ∈ Submodule.span S {m} := by
    rw [← v_smul_sum hP, ← pure_eq_sum hm]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self m)
  have h2 : Submodule.span S {a 0} ≤ Submodule.span S {m} :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr
      ((Submodule.span_singleton_le_iff_mem _ _).mpr h1 (a_mem_span _ 0))
  refine h2 ?_
  rw [pure_eq_sum hm']
  exact Submodule.sum_mem _ fun k _ => a_mem_span 0 k

theorem pure_of_dV_eq_zero {m : V} (h : dV m = 0) : ∀ b ∈ m.support, b.2 = [] := by
  intro b hb
  have := Finset.le_sup (f := fun b : B => b.2.length) hb
  rw [← dV, h] at this
  exact List.eq_nil_of_length_eq_zero (Nat.le_zero.mp this)

/-! ### Degree in the free algebra -/

theorem degFn_eq_nd {t : S} (ht : t ≠ 0) : FA.degFn t = (nd t : WithBot ℕ) := by
  obtain ⟨u, hu, hdeg⟩ := FA.exists_degFn_eq ht
  have hnd : nd t = u.toList.length := by
    refine le_antisymm (Finset.sup_le fun w hw => ?_) (Finset.le_sup (f := fun w : FreeMonoid L => w.toList.length) hu)
    have := FA.le_degFn hw
    rw [hdeg] at this
    exact_mod_cast this
  rw [hdeg, hnd]

theorem nd_mul {t s : S} (ht : t ≠ 0) (hs : s ≠ 0) : nd (t * s) = nd t + nd s := by
  have hmul : FA.degFn (t * s) = FA.degFn t + FA.degFn s :=
    (FA.filtration (ZMod 2) L).deg_mul_of_oneTerm
      ((FA.filtration (ZMod 2) L).hasNTermWeakAlgorithm_of_hasWeakAlgorithm
        FA.hasWeakAlgorithm_filtration 1) t s
  have hts : t * s ≠ 0 := by
    intro h
    rw [h, FA.degFn_zero, degFn_eq_nd ht, degFn_eq_nd hs] at hmul
    exact absurd hmul.symm (by simp)
  rw [degFn_eq_nd hts, degFn_eq_nd ht, degFn_eq_nd hs] at hmul
  exact_mod_cast hmul

theorem eq_one_of_nd_eq_zero {t : S} (ht : t ≠ 0) (h : nd t = 0) : t = 1 := by
  classical
  have hsupp : ∀ u ∈ t.coeff.support, u = 1 := by
    intro u hu
    have := Finset.le_sup (f := fun w : FreeMonoid L => w.toList.length) hu
    rw [← nd, h, Nat.le_zero] at this
    exact FreeMonoid.ext (List.length_eq_zero_iff.mp this)
  obtain ⟨u0, hu0⟩ := FA.support_nonempty ht
  have h1 : (1 : FreeMonoid L) ∈ t.coeff.support := hsupp u0 hu0 ▸ hu0
  refine MonoidAlgebra.coeff_injective (Finsupp.ext fun w => ?_)
  rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hw : (1 : FreeMonoid L) = w
  · subst hw
    rw [ite_eq_left rfl]
    exact zmod2_eq_one (Finsupp.mem_support_iff.mp h1)
  · rw [ite_eq_right (Ne.symm hw)]
    exact Finsupp.notMem_support_iff.mp fun hw' => hw (hsupp w hw').symm

/-! ### `Rn` has ACC on principal left ideals -/

theorem op_zero_smul (n : V) : (MulOpposite.op (0 : S)) • n = 0 := by
  rw [MulOpposite.op_zero, zero_smul]

open Classical in
/-- The potential function: it strictly drops along a strict inclusion `R x ⊊ R x'` of
principal left ideals. -/
noncomputable def μ (x : Rn) : ℕ ×ₗ ℕ :=
  if x.fst ≠ 0 then toLex (0, nd x.fst)
  else if x.snd ≠ 0 then toLex (1, dV x.snd) else toLex (2, 0)

theorem μ_of_fst_ne {x : Rn} (h : x.fst ≠ 0) : μ x = toLex (0, nd x.fst) := by
  rw [μ, ite_eq_left h]

theorem μ_of_snd_ne {x : Rn} (h : x.fst = 0) (h' : x.snd ≠ 0) :
    μ x = toLex (1, dV x.snd) := by
  rw [μ, ite_eq_right (not_not.mpr h), ite_eq_left h']

theorem μ_of_zero {x : Rn} (h : x.fst = 0) (h' : x.snd = 0) : μ x = toLex (2, 0) := by
  rw [μ, ite_eq_right (not_not.mpr h), ite_eq_right (not_not.mpr h')]

theorem μ_ge_one {x : Rn} (h : x.fst = 0) : toLex (1, 0) ≤ μ x := by
  by_cases h' : x.snd = 0
  · rw [μ_of_zero h h']; exact Prod.Lex.toLex_le_toLex.mpr (Or.inl (by norm_num))
  · rw [μ_of_snd_ne h h']; exact Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl, Nat.zero_le _⟩)

theorem μ_lt {x x' : Rn} (h1 : x ∈ Ideal.span {x'}) (h2 : x' ∉ Ideal.span {x}) :
    μ x' < μ x := by
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp h1
  have hy1 : y.fst ≠ 1 := by
    intro h
    refine h2 ?_
    rw [Ideal.span_singleton_mul_left_unit
      (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (h ▸ isUnit_one))]
    exact Ideal.mem_span_singleton_self x'
  have hfst : (y * x').fst = y.fst * x'.fst := rfl
  by_cases hs' : x'.fst = 0
  · have hs : (y * x').fst = 0 := by rw [hfst, hs', mul_zero]
    have hsnd : (y * x').snd = y.fst • x'.snd := by
      rw [TrivSqZeroExt.snd_mul, hs', op_zero_smul, add_zero]
    have hm' : x'.snd ≠ 0 := by
      intro hm'
      refine h2 ?_
      rw [show x' = 0 from TrivSqZeroExt.ext hs' hm']
      exact Submodule.zero_mem _
    rw [μ_of_snd_ne hs' hm']
    by_cases hm : (y * x').snd = 0
    · rw [μ_of_zero hs hm]; exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (by norm_num))
    rw [μ_of_snd_ne hs hm]
    have ht : y.fst ≠ 0 := by
      intro ht; rw [hsnd, ht, zero_smul] at hm; exact hm rfl
    by_cases hd' : dV x'.snd = 0
    · by_cases hd : dV (y * x').snd = 0
      · exfalso
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
          (mem_span_of_pure hm (pure_of_dV_eq_zero hd) (pure_of_dV_eq_zero hd'))
        refine h2 (Ideal.mem_span_singleton'.mpr ⟨TrivSqZeroExt.inl c, ?_⟩)
        refine TrivSqZeroExt.ext ?_ ?_
        · rw [TrivSqZeroExt.fst_mul, hs, mul_zero, hs']
        · rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inl, hs,
            op_zero_smul, add_zero]
          exact hc
      · rw [hd']
        exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, Nat.pos_of_ne_zero hd⟩)
    · have hge := dV_smul_ge ht (Nat.one_le_iff_ne_zero.mpr hd')
      have hnd : nd y.fst ≠ 0 := fun h => hy1 (eq_one_of_nd_eq_zero ht h)
      rw [← hsnd] at hge
      exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, by omega⟩)
  · rw [μ_of_fst_ne hs']
    by_cases hs : (y * x').fst = 0
    · exact lt_of_lt_of_le (Prod.Lex.toLex_lt_toLex.mpr (Or.inl (by norm_num))) (μ_ge_one hs)
    rw [μ_of_fst_ne hs]
    have ht : y.fst ≠ 0 := by
      intro ht; rw [hfst, ht, zero_mul] at hs; exact hs rfl
    have hnd : nd y.fst ≠ 0 := fun h => hy1 (eq_one_of_nd_eq_zero ht h)
    have := nd_mul ht hs'
    rw [← hfst] at this
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, by omega⟩)

theorem wellFoundedGT_Rn : WellFoundedGT {I : Ideal Rn // I.IsPrincipal} := by
  let g : {I : Ideal Rn // I.IsPrincipal} → Rn := fun I =>
    haveI := I.property; Submodule.IsPrincipal.generator I.val
  have hg : ∀ I : {I : Ideal Rn // I.IsPrincipal}, Ideal.span {g I} = I.val := fun I => by
    have := I.property; exact Submodule.IsPrincipal.span_singleton_generator I.val
  refine Subrelation.wf (r := InvImage (· < ·) (fun I => μ (g I))) ?_
    (InvImage.wf _ wellFounded_lt)
  intro J I hIJ
  change I < J at hIJ
  refine μ_lt (x := g I) (x' := g J) ?_ ?_
  · rw [hg J]
    exact hIJ.le (by rw [← hg I]; exact Ideal.mem_span_singleton_self _)
  · intro h
    rw [hg I] at h
    refine (not_le_of_gt hIJ) ?_
    change J.val ≤ I.val
    rw [← hg J]
    exact (Ideal.span_singleton_le_iff_mem _).mpr h

/-! ### `M₂(Rn)` fails ACC on principal left ideals -/

/-- No single `t` shifts both `aₖ ↦ aₖ₊₁` and `aₖ₊₁ ↦ aₖ₊₂` (Nielsen §5, mirrored). -/
theorem no_shift (t : S) (k : ℤ) (h0 : t • a k = a (k + 1)) (h1 : t • a (k + 1) = a (k + 2)) :
    False := by
  classical
  have ht : t ≠ 0 := by
    rintro rfl
    rw [zero_smul] at h0
    have := congrArg (fun m : V => m (k + 1, [])) h0
    simp [a] at this
  let p : L → Bool := fun x => x == L.r
  let c : FreeMonoid L → List L := fun u => (FreeMonoid.toList u).rdropWhile p
  let j : FreeMonoid L → ℕ := fun u => ((FreeMonoid.toList u).rtakeWhile p).length
  have hdecomp : ∀ u, FreeMonoid.toList u = c u ++ List.replicate (j u) L.r := by
    intro u
    have hrep : (FreeMonoid.toList u).rtakeWhile p = List.replicate (j u) L.r :=
      List.eq_replicate_iff.mpr ⟨rfl, fun b hb => by
        simpa [p] using List.mem_rtakeWhile_imp hb⟩
    rw [← hrep]
    exact List.rdropWhile_append_rtakeWhile.symm
  have hact : ∀ u i, wact (FreeMonoid.toList u) (a i) = wact (c u) (a (i - j u)) := by
    intro u i
    rw [hdecomp u, wact_append, mul_apply_eq_comp, wact_replicate_r]
  have hinj : ∀ u u', c u = c u' → j u = j u' → u = u' := by
    intro u u' hc hj
    apply FreeMonoid.ext
    rw [hdecomp u, hdecomp u', hc, hj]
  obtain ⟨u1, hu1, hmax1⟩ := Finset.exists_max_image t.coeff.support (fun u => (c u).length)
    (FA.support_nonempty ht)
  obtain ⟨us, hus, hmin⟩ := Finset.exists_min_image
    (t.coeff.support.filter fun u => (c u).length = (c u1).length) j
    ⟨u1, Finset.mem_filter.mpr ⟨hu1, rfl⟩⟩
  obtain ⟨husupp, husl⟩ := Finset.mem_filter.mp hus
  -- choose the shift `e ∈ {0, 1}` so that the leading word acts without reduction
  have hexact : ∃ e : ℤ, (e = 0 ∨ e = 1) ∧
      wact (c us) (a (k - j us + e)) = Finsupp.single (k - j us + e, c us) 1 := by
    rcases eq_or_ne (c us) [] with hc | hc
    · refine ⟨0, Or.inl rfl, ?_⟩
      rw [hc, wact_nil, one_apply_eq_self, a]
    · have hlast := List.rdropWhile_last_not p (FreeMonoid.toList us) hc
      have hsplit := List.dropLast_append_getLast hc
      set x := (c us).getLast hc with hx
      have hsingle : ∀ i, ¬ (∃ q, x = L.v q ∧ IsTop q i) →
          wact (c us) (a i) = Finsupp.single (i, c us) 1 := by
        intro i hi
        cases hxe : x with
        | r => exact absurd (by simp [p, ← hxe]) hlast
        | v q =>
          have hnt : ¬ IsTop q i := fun h => hi ⟨q, hxe, h⟩
          conv_lhs => rw [← hsplit]
          rw [wact_append, mul_apply_eq_comp, hxe, wact_cons, wact_nil, mul_one, a,
            ρ_single_one, img_nil_v_not_top hnt, wact_tail _ _ (List.cons_ne_nil _ _)]
          conv_rhs => rw [← hsplit, hxe]
      by_cases htop : ∃ q, x = L.v q ∧ IsTop q (k - j us)
      · refine ⟨1, Or.inr rfl, hsingle _ ?_⟩
        rintro ⟨q', hq', ht'⟩
        obtain ⟨q, hq, htq⟩ := htop
        rw [hq] at hq'
        cases hq'
        have := htq.2 _ ht'.1
        omega
      · exact ⟨0, Or.inl rfl, by rw [add_zero]; exact hsingle _ htop⟩
  obtain ⟨e, he, hex⟩ := hexact
  set β : B := (k - j us + e, c us)
  have hne : (t • a (k + e)) β ≠ 0 := by
    rw [smul_apply, Finset.sum_eq_single us]
    · rw [hact, show k + e - (j us : ℤ) = k - j us + e by ring, hex, Finsupp.single_eq_same,
        mul_one]
      exact Finsupp.mem_support_iff.mp husupp
    · intro u hu hne
      rw [hact]
      by_contra hval
      have hval' : wact (c u) (a (k + e - j u)) β ≠ 0 := right_ne_zero_of_mul hval
      rcases mem_support_wact_a (c u) _ β (Finsupp.mem_support_iff.mpr hval') with h | ⟨h, h'⟩
      · have := hmax1 u hu
        simp only [β] at h
        omega
      · simp only [β] at h h'
        have hlen : (c u).length = (c u1).length := by rw [← h, husl]
        have hj := hmin u (Finset.mem_filter.mpr ⟨hu, hlen⟩)
        exact hne (hinj u us h.symm (by omega))
    · intro h; exact absurd husupp h
  have heq : t • a (k + e) = a (k + e + 1) := by
    rcases he with rfl | rfl
    · simpa using h0
    · rw [h1]; congr 1; ring
  rw [heq, a, Finsupp.single_apply] at hne
  split_ifs at hne with hβ
  · obtain ⟨h1', -⟩ := Prod.mk.inj hβ
    omega
  · exact hne rfl

/-- The chain matrices `[[aₖ, aₖ₊₁], [0, 0]]`. -/
noncomputable def chainMat (k : ℤ) : Matrix (Fin 2) (Fin 2) Rn :=
  !![TrivSqZeroExt.inr (a k), TrivSqZeroExt.inr (a (k + 1)); 0, 0]

theorem inl_mul_inr' (s : S) (m : V) :
    (TrivSqZeroExt.inl s : Rn) * TrivSqZeroExt.inr m = TrivSqZeroExt.inr (s • m) :=
  TrivSqZeroExt.inl_mul_inr s m

theorem mul_inr_snd (y : Rn) (m : V) : (y * TrivSqZeroExt.inr m).snd = y.fst • m := by
  rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_inr, op_zero_smul, add_zero]

theorem chainMat_mem (k : ℤ) : chainMat k ∈ Ideal.span {chainMat (k + 1)} := by
  refine Ideal.mem_span_singleton'.mpr ⟨!![TrivSqZeroExt.inl (gen .r), 0; 0, 0], ?_⟩
  refine Matrix.ext fun i i' => ?_
  fin_cases i <;> fin_cases i' <;>
    simp [chainMat, Matrix.mul_apply, Fin.sum_univ_two, inl_mul_inr', gen_r_smul_a]

theorem chainMat_not_mem (k : ℤ) : chainMat (k + 1) ∉ Ideal.span {chainMat k} := by
  intro h
  obtain ⟨X, hX⟩ := Ideal.mem_span_singleton'.mp h
  have e0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) Rn => (M 0 0).snd) hX
  have e1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) Rn => (M 0 1).snd) hX
  simp only [chainMat, Matrix.mul_apply, Fin.sum_univ_two] at e0 e1
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, mul_zero, add_zero] at e0 e1
  rw [mul_inr_snd, TrivSqZeroExt.snd_inr] at e0 e1
  exact no_shift (X 0 0).fst k e0 (by rw [e1]; congr 1; ring)

theorem not_wellFoundedGT_matrix :
    ¬ WellFoundedGT {I : Ideal (Matrix (Fin 2) (Fin 2) Rn) // I.IsPrincipal} :=
  not_wellFoundedGT_isPrincipal_of_span_chain (fun n : ℕ => chainMat n)
    (fun n => by simpa using chainMat_mem n) (fun n => by simpa using chainMat_not_mem n)

end NielsenACCP

/-- **Nielsen's ring**, mirrored to the left: `𝔽₂⟨r, v_p⟩ ⋉ V` (see the module docstring).  It
has ACC on principal left ideals (`P_88_left_nielsenRing`), while `M₂` of it does not
(`not_P_88_left_matrix_nielsenRing`). -/
def NielsenRing : Type := NielsenACCP.Rn

open NielsenACCP in
noncomputable instance : Ring NielsenRing := inferInstanceAs (Ring NielsenACCP.Rn)

theorem P_88_left_nielsenRing : P_88.left NielsenRing := NielsenACCP.wellFoundedGT_Rn

theorem not_P_88_left_matrix_nielsenRing :
    ¬ P_88.left (Matrix (Fin 2) (Fin 2) NielsenRing) :=
  NielsenACCP.not_wellFoundedGT_matrix

end DartLean
