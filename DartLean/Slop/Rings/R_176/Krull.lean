module

public import DartLean.Slop.Endomorphism.EndFinsuppTranspose
public import DartLean.Slop.Dimension.ClassicalKrullConstructions
public import Mathlib.Order.Filter.FilterProduct
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

/-! # `RING_000176` has infinite classical Krull dimension

Work with `T(K)`, the upper triangular `ω × ω` matrices over a field `K` (so `R_176 = T(ℚ)`).

* **`F(K)`, the matrices with finitely many nonzero rows, is a prime ideal.**  If `a, b ∉ F`, pick
  stages `B 0 < B 1 < ⋯` and, at stage `n`, a nonzero entry `a_{i k}` with `i ≥ B n` and a nonzero
  entry `b_{h m}` with `h ≥ k`, and let `B (n + 1) = m + 1`.  With `t = ∑ₙ E_{kₙ hₙ}` the only
  contribution to `(a t b)_{iₙ mₙ}` is `a_{iₙ kₙ} b_{hₙ mₙ} ≠ 0`, so `a t b ∉ F`.
* **A window map.**  Let `L = K^ℕ / 𝒰` (an ultrapower; a field) and
  `φ(a)_{ij} = [n ↦ a_{n² + i, n² + j}]`.  Since the entries between positions `n² + i` and `n² + j`
  are all entries of `a`, `φ : T(K) → T(L)` is a ring map; it is onto because the windows
  `[n², n² + 2n]` are disjoint; it kills `F(K)`; and it also kills the non-finite-rank diagonal
  idempotent supported on the last positions `n² + 2n` of the windows.
* So `F(K) ⊊ φ⁻¹ F(L)`, and by induction (applied to `L`) `T(K)` has strict chains of primes of
  every finite length starting at `F(K)`.
-/

namespace DartLean

namespace R_176.Krull

open EndFinsupp Filter

variable (K : Type) [Field K]

/-- Upper triangular `ω × ω` matrices over `K`, as a subalgebra of `End_K(K^{(ℕ)})`. -/
noncomputable def UTSub : Subalgebra K (Module.End K (ℕ →₀ K)) where
  carrier := {f | ∀ i j : ℕ, j < i → entry f i j = 0}
  mul_mem' := by
    intro f g hf hg i j hji
    rw [entry_def, mul_apply_eq_comp]
    refine apply_eq_zero_of_forall f _ i fun k hk => ?_
    have hkj : ¬ j < k := fun hjk => Finsupp.mem_support_iff.mp hk (hg k j hjk)
    exact hf i k (lt_of_le_of_lt (not_lt.mp hkj) hji)
  add_mem' := by
    intro f g hf hg i j hji
    rw [entry_def, LinearMap.add_apply, Finsupp.add_apply, ← entry_def, ← entry_def,
      hf i j hji, hg i j hji, add_zero]
  algebraMap_mem' := by
    intro q i j hji
    rw [entry_def, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self,
      Finsupp.smul_apply, Finsupp.single_eq_of_ne' hji.ne, smul_zero]

/-- `T(K)`. -/
@[implicit_reducible]
def UT : Type := ↥(UTSub K)

noncomputable instance : Ring (UT K) :=
  show Ring ↥(UTSub K) from Subalgebra.toRing (R := K) (A := Module.End K (ℕ →₀ K)) (UTSub K)

instance : CoeOut (UT K) (Module.End K (ℕ →₀ K)) := ⟨Subtype.val⟩

variable {K}

@[simp] theorem UT.val_one : ((1 : UT K) : Module.End K (ℕ →₀ K)) = 1 := rfl
@[simp] theorem UT.val_zero : ((0 : UT K) : Module.End K (ℕ →₀ K)) = 0 := rfl
@[simp] theorem UT.val_mul (a b : UT K) :
    ((a * b : UT K) : Module.End K (ℕ →₀ K)) = (a : Module.End K (ℕ →₀ K)) * b := rfl
@[simp] theorem UT.val_add (a b : UT K) :
    ((a + b : UT K) : Module.End K (ℕ →₀ K)) = (a : Module.End K (ℕ →₀ K)) + b := rfl
@[simp] theorem UT.val_neg (a : UT K) :
    ((-a : UT K) : Module.End K (ℕ →₀ K)) = -(a : Module.End K (ℕ →₀ K)) := rfl

/-- The `(i, j)` entry. -/
noncomputable abbrev E (a : UT K) (i j : ℕ) : K := entry a.val i j

theorem E_upper (a : UT K) {i j : ℕ} (h : j < i) : E a i j = 0 := a.property i j h

theorem UT_ext {a b : UT K} (h : ∀ i j, E a i j = E b i j) : a = b :=
  Subtype.ext (ext_of_entry h)

theorem E_add (a b : UT K) (i j : ℕ) : E (a + b) i j = E a i j + E b i j := by
  simp [E, entry_def]

theorem E_zero (i j : ℕ) : E (0 : UT K) i j = 0 := by simp [E, entry_def]

theorem E_neg (a : UT K) (i j : ℕ) : E (-a) i j = - E a i j := by simp [E, entry_def]

theorem E_one (i j : ℕ) : E (1 : UT K) i j = if i = j then 1 else 0 := by
  change entry (1 : Module.End K (ℕ →₀ K)) i j = _
  rw [entry_def, one_apply_eq_self, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

/-- The product, entrywise. -/
theorem E_mul (a b : UT K) (i j : ℕ) :
    E (a * b) i j = ∑ k ∈ Finset.range (j + 1), E a i k * E b k j := by
  change entry (a.val * b.val) i j = _
  rw [entry_mul, Finsupp.sum_of_support_subset _ (s := Finset.range (j + 1)) ?_ _ (by simp)]
  · exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · intro k hk
    rw [Finset.mem_range]
    by_contra hcon
    exact Finsupp.mem_support_iff.mp hk (b.property k j (by omega))

/-- The upper triangular matrix with prescribed entries on and above the diagonal. -/
noncomputable def ofEntries (c : ℕ → ℕ → K) : UT K :=
  ⟨Finsupp.linearCombination K fun j => Finsupp.onFinset (Finset.range (j + 1))
      (fun i => if i ≤ j then c i j else 0) (fun i hi => by
        rw [Finset.mem_range]; by_contra h; exact hi (ite_eq_right (by omega))), by
    intro i j hji
    rw [entry_def, Finsupp.linearCombination_single, one_smul, Finsupp.onFinset_apply,
      ite_eq_right (by omega)]⟩

theorem E_ofEntries (c : ℕ → ℕ → K) (i j : ℕ) :
    E (ofEntries c) i j = if i ≤ j then c i j else 0 := by
  simp only [E, ofEntries, entry_def, Finsupp.linearCombination_single, one_smul,
    Finsupp.onFinset_apply]

/-! ### The prime ideal of finitely-many-rows matrices -/

/-- `a` has only finitely many nonzero rows. -/
def FinRows (a : UT K) : Prop := ∃ N, ∀ i j, N ≤ i → E a i j = 0

variable (K) in
/-- `F(K)`: the matrices with finitely many nonzero rows (= the finite-rank ones). -/
noncomputable def F : TwoSidedIdeal (UT K) :=
  TwoSidedIdeal.mk' {a | FinRows a} ⟨0, fun i j _ => E_zero i j⟩
    (fun ⟨M, hM⟩ ⟨N, hN⟩ => ⟨max M N, fun i j h => by
      rw [E_add, hM i j (le_of_max_le_left h), hN i j (le_of_max_le_right h), add_zero]⟩)
    (fun ⟨M, hM⟩ => ⟨M, fun i j h => by rw [E_neg, hM i j h, neg_zero]⟩)
    (fun {x y} ⟨M, hM⟩ => ⟨M, fun i j h => by
      rw [E_mul]
      refine Finset.sum_eq_zero fun k _ => ?_
      rcases lt_or_ge k i with hk | hk
      · rw [E_upper x hk, zero_mul]
      · rw [hM k j (h.trans hk), mul_zero]⟩)
    (fun {x y} ⟨M, hM⟩ => ⟨M, fun i j h => by
      rw [E_mul]
      exact Finset.sum_eq_zero fun k _ => by rw [hM i k h, zero_mul]⟩)

theorem mem_F {a : UT K} : a ∈ F K ↔ FinRows a := TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

theorem exists_entry_of_not_mem_F {a : UT K} (ha : a ∉ F K) :
    ∀ N, ∃ i j, N ≤ i ∧ E a i j ≠ 0 := by
  intro N
  by_contra h
  push Not at h
  exact ha (mem_F.mpr ⟨N, h⟩)

/-- **`F(K)` is prime.** -/
theorem isPrimeIdeal_F : IsPrimeIdeal (F K) := by
  classical
  refine ⟨fun h => ?_, fun a b hab => ?_⟩
  · obtain ⟨N, hN⟩ := mem_F.mp (show (1 : UT K) ∈ F K by rw [h]; trivial)
    have := hN N N le_rfl
    rw [E_one, ite_eq_left rfl] at this
    exact one_ne_zero this
  by_contra hcon
  push Not at hcon
  choose ra ca hra hca using exists_entry_of_not_mem_F hcon.1
  choose rb cb hrb hcb using exists_entry_of_not_mem_F hcon.2
  have hcaa : ∀ N, ra N ≤ ca N := fun N => by
    by_contra h; exact hca N (E_upper a (by omega))
  have hcbb : ∀ N, rb N ≤ cb N := fun N => by
    by_contra h; exact hcb N (E_upper b (by omega))
  -- stage bounds
  let B : ℕ → ℕ := fun n => Nat.rec 0 (fun _ x => cb (ca x) + 1) n
  have hBs : ∀ n, B (n + 1) = cb (ca (B n)) + 1 := fun n => rfl
  let i : ℕ → ℕ := fun n => ra (B n)
  let k : ℕ → ℕ := fun n => ca (B n)
  let h : ℕ → ℕ := fun n => rb (k n)
  let m : ℕ → ℕ := fun n => cb (k n)
  have hBi : ∀ n, B n ≤ i n := fun n => hra (B n)
  have hik : ∀ n, i n ≤ k n := fun n => hcaa (B n)
  have hkh : ∀ n, k n ≤ h n := fun n => hrb (k n)
  have hhm : ∀ n, h n ≤ m n := fun n => hcbb (k n)
  have hmB : ∀ n, m n < B (n + 1) := fun n => by rw [hBs]; exact Nat.lt_succ_self _
  have hBmono : Monotone B := monotone_nat_of_le_succ fun n => by
    have := hBi n; have := hik n; have := hkh n; have := hhm n; have := hmB n; omega
  have hBn : ∀ n, n ≤ B n := fun n => by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have := hBi n; have := hik n; have := hkh n; have := hhm n; have := hmB n; omega
  -- across stages
  have hlt : ∀ {n n'}, n < n' → m n < i n' := fun {n n'} hnn => by
    have := hmB n; have := hBmono (show n + 1 ≤ n' by omega); have := hBi n'; omega
  have hinj : ∀ {n n'}, h n = h n' → n = n' := fun {n n'} he => by
    rcases lt_trichotomy n n' with hl | hl | hl
    · have := hlt hl; have := hhm n; have := hik n'; have := hkh n'; omega
    · exact hl
    · have := hlt hl; have := hhm n'; have := hik n; have := hkh n; omega
  let t : UT K := ofEntries fun x y => if ∃ n, x = k n ∧ y = h n then 1 else 0
  have ht : ∀ x y, E t x y ≠ 0 → ∃ n, x = k n ∧ y = h n := fun x y hxy => by
    by_contra hn
    rw [E_ofEntries, ite_eq_right hn, ite_self] at hxy
    exact hxy rfl
  have hentry : ∀ n, E (a * t * b) (i n) (m n) = E a (i n) (k n) * E b (h n) (m n) := by
    intro n
    have hat : E (a * t) (i n) (h n) = E a (i n) (k n) := by
      rw [E_mul, Finset.sum_eq_single (k n)]
      · rw [E_ofEntries, ite_eq_left (hkh n), ite_eq_left ⟨n, rfl, rfl⟩, mul_one]
      · intro x _ hx
        by_cases h0 : E t x (h n) = 0
        · rw [h0, mul_zero]
        · obtain ⟨n', hx', hh'⟩ := ht x (h n) h0
          exact absurd (hx'.trans (by rw [hinj hh'.symm])) hx
      · intro hx; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (hkh n))) hx
    rw [E_mul, Finset.sum_eq_single (h n), hat]
    · intro y _ hy
      by_cases hb0 : E b y (m n) = 0
      · rw [hb0, mul_zero]
      have hym : y ≤ m n := by by_contra hc; exact hb0 (E_upper b (by omega))
      rw [E_mul, Finset.sum_eq_zero, zero_mul]
      intro x _
      by_cases h0 : E t x y = 0
      · rw [h0, mul_zero]
      obtain ⟨n', rfl, rfl⟩ := ht x y h0
      have hne : n' ≠ n := fun he => hy (by rw [he])
      rcases lt_or_gt_of_ne hne with hl | hl
      · have := hlt hl; have := hhm n'
        rw [E_upper a (show k n' < i n by
          have := hlt hl; have := hkh n'; have := hhm n'; omega), zero_mul]
      · exfalso
        have := hlt hl; have := hik n'; have := hkh n'; omega
    · intro hy; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (hhm n))) hy
  obtain ⟨N, hN⟩ := mem_F.mp (hab t)
  have := hN (i N) (m N) ((hBn N).trans (hBi N))
  rw [hentry] at this
  exact mul_ne_zero (hca _) (hcb _) this

/-! ### The window map into an ultrapower -/

variable (K) in
/-- The ultrapower `K^ℕ / 𝒰` along a nonprincipal ultrafilter. -/
abbrev L : Type := ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ).Germ K

/-- The window function `n ↦ a_{n² + i, n² + j}`. -/
noncomputable def win (a : UT K) (i j : ℕ) : ℕ → K := fun n => E a (n * n + i) (n * n + j)

theorem win_mul (a b : UT K) (i j : ℕ) :
    ((win (a * b) i j : ℕ → K) : L K) =
      ∑ k ∈ Finset.range (j + 1), (if i ≤ k then (win a i k : L K) else 0) *
        (if k ≤ j then (win b k j : L K) else 0) := by
  have hfun : win (a * b) i j =
      ∑ k ∈ Finset.range (j + 1), (fun n => E a (n * n + i) (n * n + k) *
        E b (n * n + k) (n * n + j)) := by
    funext n
    rw [Finset.sum_apply, win, E_mul, show n * n + j + 1 = n * n + (j + 1) by omega,
      Finset.sum_range_add, Finset.sum_eq_zero (fun x hx => by
        rw [E_upper a (show x < n * n + i by have := Finset.mem_range.mp hx; omega), zero_mul]),
      zero_add]
  rw [hfun]
  change Filter.Germ.coeRingHom _ _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
  split_ifs with hik
  · rfl
  · rw [zero_mul]
    change ((_ : ℕ → K) : L K) = _
    convert Filter.Germ.coe_zero (l := ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ)) (M := K)
      using 2
    funext n
    rw [E_upper a (show n * n + k < n * n + i by omega), zero_mul]
    rfl

variable (K) in
/-- **The window map** `φ(a)_{ij} = [n ↦ a_{n² + i, n² + j}]`. -/
noncomputable def phi : UT K →+* UT (L K) where
  toFun a := ofEntries fun i j => (win a i j : L K)
  map_one' := UT_ext fun i j => by
    rw [E_ofEntries, E_one]
    split_ifs with h1 h2 h2
    · subst h2
      rw [← Filter.Germ.coe_one]
      congr 1
      funext n
      rw [win, E_one, ite_eq_left rfl]
      rfl
    · rw [← Filter.Germ.coe_zero]
      congr 1
      funext n
      rw [win, E_one, ite_eq_right (by omega)]
      rfl
    · exact absurd (h2 ▸ le_rfl) h1
    · rfl
  map_mul' a b := UT_ext fun i j => by
    rw [E_ofEntries, E_mul]
    split_ifs with hij
    · rw [win_mul a b i j]
      exact Finset.sum_congr rfl fun k _ => by rw [E_ofEntries, E_ofEntries]
    · refine (Finset.sum_eq_zero fun k hk => ?_).symm
      rw [E_ofEntries, E_ofEntries]
      have := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      rw [ite_eq_right (show ¬ i ≤ k by omega), zero_mul]
  map_zero' := UT_ext fun i j => by
    rw [E_ofEntries, E_zero]
    split_ifs
    · rw [← Filter.Germ.coe_zero]
      congr 1
    · rfl
  map_add' a b := UT_ext fun i j => by
    rw [E_ofEntries, E_add, E_ofEntries, E_ofEntries]
    split_ifs
    · rw [← Filter.Germ.coe_add]
      congr 1
    · rw [add_zero]

theorem E_phi (a : UT K) (i j : ℕ) :
    E (phi K a) i j = if i ≤ j then (win a i j : L K) else 0 := E_ofEntries _ i j

theorem eventually_ge (N : ℕ) :
    ∀ᶠ n in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ), N ≤ n :=
  Nat.hyperfilter_le_atTop (Filter.eventually_ge_atTop N)

/-- `φ` is onto: fill the windows `[n², n² + 2n]` (which are disjoint) with representatives. -/
theorem phi_surjective : Function.Surjective (phi K) := by
  intro M
  have hrep : ∀ g : L K, ∃ f : ℕ → K, (f : L K) = g := fun g =>
    Filter.Germ.inductionOn g fun f => ⟨f, rfl⟩
  choose rep hrep using hrep
  refine ⟨ofEntries fun x y => if Nat.sqrt x = Nat.sqrt y then
    rep (E M (x - Nat.sqrt x * Nat.sqrt x) (y - Nat.sqrt y * Nat.sqrt y)) (Nat.sqrt x) else 0,
    UT_ext fun i j => ?_⟩
  rw [E_phi]
  split_ifs with hij
  · rw [← hrep (E M i j)]
    refine Filter.Germ.coe_eq.mpr ?_
    filter_upwards [eventually_ge j] with n hn
    have hi : Nat.sqrt (n * n + i) = n := Nat.sqrt_add_eq n (by omega)
    have hj : Nat.sqrt (n * n + j) = n := Nat.sqrt_add_eq n (by omega)
    rw [win, E_ofEntries, ite_eq_left (by omega), hi, hj, ite_eq_left rfl, Nat.add_sub_cancel_left,
      Nat.add_sub_cancel_left]
  · exact (E_upper M (by omega)).symm

theorem phi_eq_zero_of_mem_F {a : UT K} (ha : a ∈ F K) : phi K a = 0 := by
  obtain ⟨N, hN⟩ := mem_F.mp ha
  refine UT_ext fun i j => ?_
  rw [E_phi, E_zero]
  split_ifs
  · rw [← Filter.Germ.coe_zero]
    refine Filter.Germ.coe_eq.mpr ?_
    filter_upwards [eventually_ge N] with n hn
    exact hN _ _ (by nlinarith)
  · rfl

/-- The diagonal idempotent on the last positions `n² + 2n` of the windows. -/
noncomputable def ylast : UT K :=
  ofEntries fun x y => if x = y ∧ x = Nat.sqrt x * Nat.sqrt x + 2 * Nat.sqrt x then 1 else 0

theorem ylast_not_mem_F : (ylast : UT K) ∉ F K := by
  intro hy
  obtain ⟨N, hN⟩ := mem_F.mp hy
  have := hN (N * N + 2 * N) (N * N + 2 * N) (by nlinarith)
  rw [ylast, E_ofEntries, ite_eq_left le_rfl, ite_eq_left ⟨rfl, by rw [Nat.sqrt_add_eq N (by omega)]⟩]
    at this
  exact one_ne_zero this

theorem phi_ylast : phi K (ylast : UT K) = 0 := by
  refine UT_ext fun i j => ?_
  rw [E_phi, E_zero]
  split_ifs
  · rw [← Filter.Germ.coe_zero]
    refine Filter.Germ.coe_eq.mpr ?_
    filter_upwards [eventually_ge (i + 1)] with n hn
    have hi : Nat.sqrt (n * n + i) = n := Nat.sqrt_add_eq n (by omega)
    rw [win, ylast, E_ofEntries, hi]
    split_ifs with h1 h2
    · omega
    · rfl
    · rfl
  · rfl

theorem comap_lt_comap {I J : TwoSidedIdeal (UT (L K))} (hIJ : I < J) :
    I.comap (phi K) < J.comap (phi K) := by
  refine lt_of_le_of_ne (TwoSidedIdeal.comap_le_comap _ hIJ.le) fun he => ?_
  obtain ⟨x, hxJ, hxI⟩ := IsConcreteLE.exists_of_lt hIJ
  obtain ⟨y, rfl⟩ := phi_surjective x
  have : y ∈ J.comap (phi K) := (TwoSidedIdeal.mem_comap _).mpr hxJ
  rw [← he, TwoSidedIdeal.mem_comap] at this
  exact hxI this

theorem F_lt_comap : F K < (F (L K)).comap (phi K) := by
  refine lt_of_le_of_ne (fun a ha => ?_) fun he => ?_
  · rw [TwoSidedIdeal.mem_comap, phi_eq_zero_of_mem_F ha]
    exact zero_mem _
  · have : (ylast : UT K) ∈ (F (L K)).comap (phi K) := by
      rw [TwoSidedIdeal.mem_comap, phi_ylast]; exact zero_mem _
    rw [← he] at this
    exact ylast_not_mem_F this

/-- **Strict chains of primes of every finite length, starting at `F(K)`.** -/
theorem exists_chain (n : ℕ) : ∀ (K : Type) [Field K], ∃ f : Fin (n + 1) → TwoSidedIdeal (UT K),
    StrictMono f ∧ (∀ i, IsPrimeIdeal (f i)) ∧ f 0 = F K := by
  induction n with
  | zero => exact fun K _ => ⟨fun _ => F K, fun i j h => absurd h (by omega),
      fun _ => isPrimeIdeal_F, rfl⟩
  | succ n ih =>
    intro K _
    obtain ⟨g, hg, hgp, hg0⟩ := ih (L K)
    refine ⟨Matrix.vecCons (F K) fun i => (g i).comap (phi K), ?_, ?_, rfl⟩
    · refine strictMono_vecCons.mpr ⟨?_, fun i j hij => comap_lt_comap (hg hij)⟩
      rw [hg0]
      exact F_lt_comap
    · intro i
      refine Fin.cases isPrimeIdeal_F (fun i => ?_) i
      change IsPrimeIdeal ((g i).comap (phi K))
      exact isPrimeIdeal_comap_of_surjective _ phi_surjective (hgp i)

theorem ringClassicalKrullDim_UT : ringClassicalKrullDim (UT K) = ⊤ := by
  rw [ringClassicalKrullDim, Order.krullDim_eq_top_iff]
  refine ⟨fun n => ?_⟩
  obtain ⟨f, hf, hfp, -⟩ := exists_chain n K
  exact ⟨LTSeries.mk n (fun i => ⟨f i, hfp i⟩) fun _ _ h => hf h, rfl⟩

end R_176.Krull

end DartLean
