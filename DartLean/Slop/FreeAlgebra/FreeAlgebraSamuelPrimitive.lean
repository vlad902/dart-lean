module

public import DartLean.Slop.RingProperties.P_74.Def
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Order.Filter.Finite

@[expose] public section

namespace DartLean

universe u

/-! # Free algebras on countably many generators are left primitive (Samuel)

For any field `k`, the free algebra `k⟨z₀, z₁, …⟩ = MonoidAlgebra k (FreeMonoid ℕ)` is left
primitive.  This is T. Y. Lam, *A First Course in Noncommutative Rings* (2nd ed., GTM 131),
**Proposition 11.23 (Samuel)** and **Corollary 11.26**, made concrete.

`V = k^{(ℕ)}` with basis `e₀, e₁, …`, and two operators

* `f`: `e₀ ↦ 0`, `eₙ₊₁ ↦ eₙ` (`fOp`);
* `g`: `eₙ ↦ e_{(n+1)²}` (`gOp`; Lam's `eᵢ ↦ e_{i²+1}`, shifted to start at `0`).

The generator `zᵢ` acts as `f gⁱ`.

* **Simple** (`exists_smul_eq`): for `v ≠ 0` with top index `M`, `f^M v = v(M) e₀`; then
  `f g² e₀ = e₃`, `f g eₘ = e_{m²+2m}` climbs arbitrarily high, and `f` walks back down.
* **Faithful** (`rep_injective`): a word `w` in `f, g` (a `List Bool`, `true = g`) sends `eₙ` to
  `e_{T w n}` once `n ≥ |w|`, and distinct words have eventually distinct `T` (`T_distinct`).
  If the numbers of `g`'s differ the growth rates differ (`T_le`, `le_T`); otherwise one peels equal
  outer letters, and an outer `g` against an outer `f^{j+1} g` is ruled out by the gap
  `(B+1)² - (A+1)² ≥ 2A + 3` (`phi_ne_sub`).  Since `i ↦ f gⁱ` encodes words in the `zᵢ`
  injectively (`enc_injective`), an element `∑ cᵤ u ≠ 0` sends a far-out `eₙ` to
  `∑ cᵤ e_{T u n}` with pairwise distinct indices, which is nonzero.

Lam's (11.23) proves faithfulness through integer polynomials and a parity argument; the growth
argument here avoids polynomials.  Lam states (11.26) for any field, as here.
-/

namespace SamuelPrimitive

/-! ### The combinatorics of `T` -/

/-- Samuel's map `n ↦ (n+1)²`. -/
def phi (n : ℕ) : ℕ := (n + 1) ^ 2

theorem phi_strictMono : StrictMono phi := fun a b h => by
  unfold phi; exact Nat.pow_lt_pow_left (by omega) (by norm_num)

theorem lt_phi (n : ℕ) : n < phi n := by unfold phi; nlinarith

theorem one_le_phi (n : ℕ) : 1 ≤ phi n := by unfold phi; exact Nat.one_le_pow _ _ (by omega)

theorem phi_succ (n : ℕ) : phi (n + 1) = phi n + 2 * n + 3 := by unfold phi; ring

theorem iterate_strictMono (k : ℕ) : StrictMono (phi^[k]) := phi_strictMono.iterate k

theorem iterate_mono_count (m : ℕ) : Monotone (fun k => phi^[k] m) :=
  monotone_nat_of_le_succ fun k => by
    simp only [Function.iterate_succ_apply']
    exact (lt_phi _).le

theorem le_iterate (k m : ℕ) : m ≤ phi^[k] m := by
  simpa using iterate_mono_count m (Nat.zero_le k)

/-- The index map of a word in `f, g` (`true = g`), read right to left as operators. -/
def T : List Bool → ℕ → ℕ
  | [], n => n
  | true :: w, n => phi (T w n)
  | false :: w, n => T w n - 1

/-- The number of `g`'s. -/
abbrev gc (w : List Bool) : ℕ := w.count true

@[simp] theorem gc_true (w : List Bool) : gc (true :: w) = gc w + 1 := by
  simp [gc]

@[simp] theorem gc_false (w : List Bool) : gc (false :: w) = gc w := by
  simp [gc]

theorem T_le (w : List Bool) (n : ℕ) : T w n ≤ phi^[gc w] n := by
  induction w with
  | nil => simp [T]
  | cons b w ih =>
      cases b
      · simp only [T, gc_false]; omega
      · simp only [T, gc_true, Function.iterate_succ_apply']
        exact phi_strictMono.monotone ih

theorem le_T (w : List Bool) (n : ℕ) (hn : w.length ≤ n) :
    phi^[gc w] (n - w.length) ≤ T w n := by
  induction w with
  | nil => simp [T]
  | cons b w ih =>
      simp only [List.length_cons] at hn ⊢
      have ih := ih (by omega)
      cases b
      · simp only [T, gc_false]
        have : phi^[gc w] (n - (w.length + 1)) < phi^[gc w] (n - w.length) :=
          iterate_strictMono _ (by omega)
        omega
      · simp only [T, gc_true, Function.iterate_succ_apply']
        refine phi_strictMono.monotone (le_trans ?_ ih)
        exact (iterate_strictMono _).monotone (by omega)

theorem sub_le_T (w : List Bool) (n : ℕ) (hn : w.length ≤ n) : n - w.length ≤ T w n :=
  (le_iterate _ _).trans (le_T w n hn)

theorem T_of_gc_eq_zero (w : List Bool) (h : gc w = 0) (n : ℕ) : T w n = n - w.length := by
  induction w with
  | nil => simp [T]
  | cons b w ih =>
      cases b
      · simp only [gc_false] at h; simp only [T, ih h, List.length_cons]; omega
      · simp at h

theorem T_replicate_append (j : ℕ) (x : List Bool) (n : ℕ) :
    T (List.replicate j false ++ x) n = T x n - j := by
  induction j with
  | zero => simp
  | succ j ih => rw [List.replicate_succ, List.cons_append, T, ih]; omega

theorem exists_split (w : List Bool) (h : 1 ≤ gc w) :
    ∃ j v, w = List.replicate j false ++ true :: v := by
  induction w with
  | nil => simp at h
  | cons b w ih =>
      cases b
      · obtain ⟨j, v, rfl⟩ := ih (by simpa using h)
        exact ⟨j + 1, v, by simp [List.replicate_succ]⟩
      · exact ⟨0, w, by simp⟩

theorem phi_ne_sub {A B c : ℕ} (hc : 1 ≤ c) (hcA : c ≤ 2 * A + 2) : phi A ≠ phi B - c := by
  intro h
  have hA := one_le_phi A
  have hB : phi B = phi A + c := by omega
  rcases le_or_gt B A with hBA | hAB
  · have := phi_strictMono.monotone hBA; omega
  · have h1 := phi_strictMono.monotone (show A + 1 ≤ B by omega)
    rw [phi_succ] at h1
    omega

/-- An outer `g` against an outer `f`. -/
theorem mixed (w w' : List Bool) (hg : 1 ≤ gc w') :
    ∀ᶠ n in Filter.atTop, phi (T w n) ≠ T w' n - 1 := by
  obtain ⟨j, v, rfl⟩ := exists_split w' hg
  filter_upwards [Filter.eventually_ge_atTop (w.length + j)] with n hn
  rw [T_replicate_append, T]
  have hA := sub_le_T w n (by omega)
  rw [show phi (T v n) - j - 1 = phi (T v n) - (j + 1) by omega]
  exact phi_ne_sub (by omega) (by omega)

/-- Different numbers of `g`'s: different growth. -/
theorem growth (u u' : List Bool) (h : gc u < gc u') :
    ∀ᶠ n in Filter.atTop, T u n < T u' n := by
  filter_upwards [Filter.eventually_ge_atTop (2 * u'.length + 2)] with n hn
  set a := n - u'.length
  have hna : n < phi a := by
    unfold phi
    have : n = a + u'.length := by omega
    nlinarith
  calc T u n ≤ phi^[gc u] n := T_le u n
    _ < phi^[gc u] (phi a) := iterate_strictMono _ hna
    _ = phi^[gc u + 1] a := (Function.iterate_succ_apply _ _ _).symm
    _ ≤ phi^[gc u'] a := iterate_mono_count a h
    _ ≤ T u' n := le_T u' n (by omega)

theorem eq_replicate_of_gc_eq_zero {u : List Bool} (h : gc u = 0) :
    u = List.replicate u.length false := by
  refine List.eq_replicate_iff.mpr ⟨rfl, fun b hb => ?_⟩
  cases b
  · rfl
  · exact absurd hb (List.count_eq_zero.mp h)

/-- **Distinct words act eventually differently.** -/
theorem T_distinct_aux (N : ℕ) : ∀ u u' : List Bool, u.length + u'.length ≤ N → u ≠ u' →
    ∀ᶠ n in Filter.atTop, T u n ≠ T u' n := by
  induction N with
  | zero =>
      intro u u' hlen hne
      exact absurd (by rw [List.length_eq_zero_iff.mp (by omega : u.length = 0),
        List.length_eq_zero_iff.mp (by omega : u'.length = 0)]) hne
  | succ N ih =>
      intro u u' hlen hne
      rcases lt_trichotomy (gc u) (gc u') with h | h | h
      · exact (growth u u' h).mono fun n hn => hn.ne
      · by_cases hz : gc u = 0
        · have hu := eq_replicate_of_gc_eq_zero hz
          have hu' := eq_replicate_of_gc_eq_zero (h ▸ hz)
          have hl : u.length ≠ u'.length := fun hl => hne (by rw [hu, hu', hl])
          filter_upwards [Filter.eventually_ge_atTop (u.length + u'.length)] with n hn
          rw [T_of_gc_eq_zero u hz, T_of_gc_eq_zero u' (h ▸ hz)]
          omega
        · match u, u', hlen, hne, h, hz with
          | [], _, _, _, _, hz => exact absurd rfl hz
          | _ :: _, [], _, _, h, hz => exact absurd (h.trans (by simp)) hz
          | true :: w, true :: w', hlen, hne, h, _ =>
              simp only [List.length_cons] at hlen
              have hw : w ≠ w' := fun hw => hne (by rw [hw])
              exact (ih w w' (by omega) hw).mono fun n hn hT =>
                hn (phi_strictMono.injective hT)
          | false :: w, false :: w', hlen, hne, _, _ =>
              simp only [List.length_cons] at hlen
              have hw : w ≠ w' := fun hw => hne (by rw [hw])
              filter_upwards [ih w w' (by omega) hw,
                Filter.eventually_ge_atTop (w.length + w'.length + 1)] with n hn hn'
              have h1 := sub_le_T w n (by omega)
              have h2 := sub_le_T w' n (by omega)
              simp only [T]
              omega
          | true :: w, false :: w', _, _, h, hz =>
              simp only [gc_true, gc_false] at h
              exact (mixed w w' (by omega)).mono fun n hn => by simpa [T] using hn
          | false :: w, true :: w', _, _, h, hz =>
              simp only [gc_true, gc_false] at h hz
              exact (mixed w' w (by omega)).mono fun n hn hT => hn (by simpa [T] using hT.symm)
      · exact (growth u' u h).mono fun n hn => hn.ne'

theorem T_distinct {u u' : List Bool} (hne : u ≠ u') :
    ∀ᶠ n in Filter.atTop, T u n ≠ T u' n :=
  T_distinct_aux _ u u' le_rfl hne

/-! ### Encoding `zᵢ ↦ f gⁱ` -/

/-- The block of `zᵢ`: `f gⁱ`. -/
def blk (i : ℕ) : List Bool := false :: List.replicate i true

/-- Words in the `zᵢ` as words in `f, g`. -/
def enc (l : List ℕ) : List Bool := l.flatMap blk

@[simp] theorem enc_nil : enc [] = [] := rfl

@[simp] theorem enc_cons (i : ℕ) (l : List ℕ) : enc (i :: l) = blk i ++ enc l := by
  simp [enc, List.flatMap_cons]

theorem enc_head (l : List ℕ) : (enc l).head? ≠ some true := by
  cases l <;> simp [blk]

theorem replicate_true_append_inj : ∀ (i j : ℕ) (X Y : List Bool), X.head? ≠ some true →
    Y.head? ≠ some true → List.replicate i true ++ X = List.replicate j true ++ Y →
    i = j ∧ X = Y
  | 0, 0, _, _, _, _, h => ⟨rfl, by simpa using h⟩
  | 0, j + 1, X, _, hX, _, h => by
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append] at h
      subst h; simp at hX
  | i + 1, 0, _, Y, _, hY, h => by
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append] at h
      subst h; simp at hY
  | i + 1, j + 1, X, Y, hX, hY, h => by
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨h1, h2⟩ := replicate_true_append_inj i j X Y hX hY h
      exact ⟨by rw [h1], h2⟩

theorem enc_injective : Function.Injective enc := by
  intro l
  induction l with
  | nil =>
      intro l' h
      cases l' with
      | nil => rfl
      | cons j l' => simp [blk] at h
  | cons i l ih =>
      intro l' h
      cases l' with
      | nil => simp [blk] at h
      | cons j l' =>
          simp only [enc_cons, blk, List.cons_append, List.cons.injEq, true_and] at h
          obtain ⟨h1, h2⟩ := replicate_true_append_inj i j _ _ (enc_head l) (enc_head l') h
          rw [h1, ih h2]

/-! ### The representation on `k^{(ℕ)}` -/

variable (K : Type u) [Field K]

/-- The space `k^{(ℕ)}`. -/
abbrev V : Type u := ℕ →₀ K

/-- `f`: `e₀ ↦ 0`, `eₙ₊₁ ↦ eₙ`. -/
noncomputable def fOp : Module.End K (V K) :=
  Finsupp.lcomapDomain (· + 1) (add_left_injective 1)

/-- `g`: `eₙ ↦ e_{(n+1)²}`. -/
noncomputable def gOp : Module.End K (V K) := Finsupp.lmapDomain K K phi

/-- A letter: `true ↦ g`, `false ↦ f`. -/
noncomputable def op (b : Bool) : Module.End K (V K) := if b then gOp K else fOp K

/-- A word in `f, g`. -/
noncomputable def opL (w : List Bool) : Module.End K (V K) := (w.map (op K)).prod

theorem fOp_apply (v : V K) (j : ℕ) : fOp K v j = v (j + 1) := by
  simp [fOp, Finsupp.comapDomain_apply]

theorem fOp_pow_apply (M : ℕ) (v : V K) (j : ℕ) : (fOp K ^ M) v j = v (j + M) := by
  induction M generalizing v with
  | zero => simp
  | succ M ih => rw [pow_succ, mul_apply_eq_comp, ih, fOp_apply, add_assoc]

theorem fOp_single {m : ℕ} (hm : 1 ≤ m) (c : K) :
    fOp K (Finsupp.single m c) = Finsupp.single (m - 1) c := by
  ext j
  rw [fOp_apply, Finsupp.single_apply, Finsupp.single_apply]
  have h : m = j + 1 ↔ m - 1 = j := by omega
  simp only [h]

theorem fOp_pow_single {m k : ℕ} (hk : k ≤ m) (c : K) :
    (fOp K ^ k) (Finsupp.single m c) = Finsupp.single (m - k) c := by
  ext j
  rw [fOp_pow_apply, Finsupp.single_apply, Finsupp.single_apply]
  have h : m = j + k ↔ m - k = j := by omega
  simp only [h]

theorem gOp_single (m : ℕ) (c : K) : gOp K (Finsupp.single m c) = Finsupp.single (phi m) c := by
  simp [gOp, Finsupp.mapDomain_single]

theorem opL_cons (b : Bool) (w : List Bool) : opL K (b :: w) = op K b * opL K w := by
  simp [opL]

theorem opL_append (w w' : List Bool) : opL K (w ++ w') = opL K w * opL K w' := by
  simp [opL]

/-- A word sends a far-out `eₙ` to `e_{T w n}`. -/
theorem opL_single (w : List Bool) (n : ℕ) (hn : w.length ≤ n) (c : K) :
    opL K w (Finsupp.single n c) = Finsupp.single (T w n) c := by
  induction w with
  | nil => simp [opL, T]
  | cons b w ih =>
      simp only [List.length_cons] at hn
      rw [opL_cons, mul_apply_eq_comp, ih (by omega)]
      cases b
      · have := sub_le_T w n (by omega)
        simp only [op, Bool.false_eq_true, ↓reduceIte, T]
        exact fOp_single K (by omega) c
      · simp [op, T, gOp_single]

/-- The monoid hom `zᵢ ↦ f gⁱ`. -/
noncomputable def zHom : FreeMonoid ℕ →* Module.End K (V K) :=
  FreeMonoid.lift fun i => opL K (blk i)

theorem prod_map_opL_blk (l : List ℕ) : (l.map fun i => opL K (blk i)).prod = opL K (enc l) := by
  induction l with
  | nil => simp [opL]
  | cons i l ih => rw [List.map_cons, List.prod_cons, ih, enc_cons, opL_append]

theorem zHom_apply (u : FreeMonoid ℕ) : zHom K u = opL K (enc u.toList) := by
  rw [zHom, FreeMonoid.lift_apply, prod_map_opL_blk]

/-- **Samuel's representation** of `k⟨z₀, z₁, …⟩` on `k^{(ℕ)}`, `zᵢ ↦ f gⁱ`. -/
noncomputable def rep : MonoidAlgebra K (FreeMonoid ℕ) →ₐ[K] Module.End K (V K) :=
  MonoidAlgebra.lift K (Module.End K (V K)) (FreeMonoid ℕ) (zHom K)

theorem rep_z (i : ℕ) : rep K (MonoidAlgebra.single (FreeMonoid.of i) 1) = opL K (blk i) := by
  rw [rep, MonoidAlgebra.lift_single, one_smul, zHom, FreeMonoid.lift_eval_of]

/-- **Faithfulness.** -/
theorem rep_injective : Function.Injective (rep K) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra hne
  have hS : a.coeff.support.Nonempty := by
    refine Finsupp.support_nonempty_iff.mpr fun h => hne ?_
    exact MonoidAlgebra.coeff_injective (by rw [h]; rfl)
  have hE : ∀ᶠ n in Filter.atTop, (∀ u ∈ a.coeff.support, (enc u.toList).length ≤ n) ∧
      ∀ u ∈ a.coeff.support, ∀ u' ∈ a.coeff.support, u ≠ u' →
        T (enc u.toList) n ≠ T (enc u'.toList) n := by
    refine ((Filter.eventually_all_finset _).mpr fun u _ => Filter.eventually_ge_atTop _).and ?_
    refine (Filter.eventually_all_finset _).mpr fun u _ =>
      (Filter.eventually_all_finset _).mpr fun u' _ => ?_
    by_cases huu : u = u'
    · exact Filter.Eventually.of_forall fun n h => absurd huu h
    · have : enc u.toList ≠ enc u'.toList := fun h =>
        huu (FreeMonoid.ext (enc_injective h))
      exact (T_distinct this).mono fun n hn _ => hn
  obtain ⟨n, hn1, hn2⟩ := hE.exists
  obtain ⟨u₀, hu₀⟩ := hS
  have key : rep K a (Finsupp.single n 1) =
      ∑ u ∈ a.coeff.support, a.coeff u • Finsupp.single (T (enc u.toList) n) (1 : K) := by
    rw [rep, MonoidAlgebra.lift_apply, Finsupp.sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [LinearMap.smul_apply, zHom_apply, opL_single K _ n (hn1 u hu)]
  have h0 := congrArg (fun v : V K => v (T (enc u₀.toList) n)) key
  simp only [ha, LinearMap.zero_apply, Finsupp.coe_zero, Pi.zero_apply,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero] at h0
  rw [Finset.sum_eq_single u₀] at h0
  · simp only [↓reduceIte] at h0
    exact (Finsupp.mem_support_iff.mp hu₀) h0.symm
  · intro b hb hb0
    simp only [hn2 b hb u₀ hu₀ hb0, ↓reduceIte]
  · intro h; exact absurd hu₀ h

/-- `f` is `z₀`. -/
theorem rep_f_pow (M : ℕ) :
    rep K (MonoidAlgebra.single (FreeMonoid.of 0) 1 ^ M) = fOp K ^ M := by
  rw [map_pow, rep_z]
  simp [opL, blk, op]

/-- Every nonzero vector reaches `e₀`. -/
theorem exists_rep_eq_single_zero {x : V K} (hx : x ≠ 0) :
    ∃ a, rep K a x = Finsupp.single 0 1 := by
  have hS : x.support.Nonempty := Finsupp.support_nonempty_iff.mpr hx
  set M := x.support.max' hS
  have hM : x M ≠ 0 := Finsupp.mem_support_iff.mp (x.support.max'_mem hS)
  have hfx : (fOp K ^ M) x = Finsupp.single 0 (x M) := by
    ext j
    rw [fOp_pow_apply, Finsupp.single_apply]
    rcases j with _ | j
    · simp
    · simp only [show ¬ (0 = j + 1) by omega, ↓reduceIte]
      by_contra hne
      have := x.support.le_max' _ (Finsupp.mem_support_iff.mpr hne)
      omega
  refine ⟨(x M)⁻¹ • MonoidAlgebra.single (FreeMonoid.of 0) 1 ^ M, ?_⟩
  rw [map_smul, rep_f_pow, LinearMap.smul_apply, hfx, Finsupp.smul_single, smul_eq_mul,
    inv_mul_cancel₀ hM]

/-- `e₀` reaches every `eₙ`. -/
theorem exists_rep_single_zero_eq (n : ℕ) :
    ∃ a, rep K a (Finsupp.single 0 1) = Finsupp.single n 1 := by
  have step : ∀ m, (∃ a, rep K a (Finsupp.single 0 1) = Finsupp.single m 1) →
      ∃ a, rep K a (Finsupp.single 0 1) = Finsupp.single (phi (phi m) - 1) 1 := by
    rintro m ⟨a, ha⟩
    refine ⟨MonoidAlgebra.single (FreeMonoid.of 2) 1 * a, ?_⟩
    rw [map_mul, mul_apply_eq_comp, ha, rep_z]
    simp only [opL, blk, List.replicate, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, mul_apply_eq_comp, op, Bool.false_eq_true, ↓reduceIte,
      gOp_single]
    exact fOp_single K (one_le_phi _) 1
  have up : ∀ N, ∃ m, N ≤ m ∧ ∃ a, rep K a (Finsupp.single 0 1) = Finsupp.single m 1 := by
    intro N
    induction N with
    | zero => exact ⟨0, le_rfl, 1, by simp⟩
    | succ N ih =>
        obtain ⟨m, hm, hR⟩ := ih
        refine ⟨phi (phi m) - 1, ?_, step m hR⟩
        have h1 := lt_phi m
        have h2 := lt_phi (phi m)
        omega
  obtain ⟨m, hm, a, ha⟩ := up n
  refine ⟨MonoidAlgebra.single (FreeMonoid.of 0) 1 ^ (m - n) * a, ?_⟩
  rw [map_mul, mul_apply_eq_comp, ha, rep_f_pow, fOp_pow_single K (by omega)]
  congr 1
  omega

/-- **Transitivity**: every nonzero vector generates everything. -/
theorem exists_rep_eq {x : V K} (hx : x ≠ 0) (z : V K) : ∃ a, rep K a x = z := by
  obtain ⟨a₀, ha₀⟩ := exists_rep_eq_single_zero K hx
  induction z using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add z w hz hw =>
      obtain ⟨a, ha⟩ := hz
      obtain ⟨b, hb⟩ := hw
      exact ⟨a + b, by rw [map_add, LinearMap.add_apply, ha, hb]⟩
  | single n c =>
      obtain ⟨a, ha⟩ := exists_rep_single_zero_eq K n
      refine ⟨c • (a * a₀), ?_⟩
      rw [map_smul, map_mul, LinearMap.smul_apply, mul_apply_eq_comp, ha₀, ha,
        Finsupp.smul_single, smul_eq_mul, mul_one]

/-- **Lam, *First Course*, (11.23) + (11.26)**: for any field `k`, the free algebra
`k⟨z₀, z₁, …⟩` on countably many generators is left primitive. -/
theorem P_74_left : P_74.left (MonoidAlgebra K (FreeMonoid ℕ)) := by
  let inst : Module (MonoidAlgebra K (FreeMonoid ℕ)) (V K) :=
    Module.compHom (V K) (rep K).toRingHom
  have hsmul : ∀ (a : MonoidAlgebra K (FreeMonoid ℕ)) (v : V K), a • v = rep K a v :=
    fun _ _ => rfl
  refine ⟨V K, inferInstance, inst, ?_, ⟨fun {a b} h => rep_injective K ?_⟩⟩
  · rw [isSimpleModule_iff_toSpanSingleton_surjective]
    refine ⟨inferInstance, fun x hx z => ?_⟩
    obtain ⟨a, ha⟩ := exists_rep_eq K hx z
    exact ⟨a, by rw [LinearMap.toSpanSingleton_apply, hsmul, ha]⟩
  · exact LinearMap.ext fun v => by simpa only [hsmul] using h v

end SamuelPrimitive

end DartLean
