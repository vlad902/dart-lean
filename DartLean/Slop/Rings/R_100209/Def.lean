module

public import DartLean.Slop.Rings.R_168.Def
public import DartLean.RingProperties.P_67.Def
public import DartLean.RingProperties.P_71.Def
public import DartLean.Slop.RingProperties.P_72.Def
public import DartLean.Slop.RingProperties.P_104.Def
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Bezout
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! # The `2`-adic completion of the eventually constant integer sequences

`R_168 = {a : ℕ → ℤ eventually constant}` is Bézout (gcds are taken coordinatewise, and a
coordinatewise function of eventually constant sequences is eventually constant) and Rickart
(`ann a` is cut out by the eventually constant idempotent `1_{a = 0}`), hence semihereditary
(`T_591`) and arithmetical (`T_227`).

Its `(2)`-adic completion `R̂` is (informally) the ring of `2`-adically **convergent** sequences in
`ℤ₂`, i.e. `C(ℕ ∪ {∞}, ℤ₂)`.  A convergent sequence may tend to `0` along valuations that
oscillate, which destroys everything above:

* `F = (2^{2i+1})ᵢ`, `G = (2^{2i + 2(i mod 2)})ᵢ` — neither divides the other near `∞`, so there is
  no `r` with `r F ∈ (G)` and `(1 - r) G ∈ (F)` (`not_arith_completion`): `R̂` is not arithmetical,
  hence not distributive and not Bézout;
* `P = (2^i [i even])ᵢ`, `Q = (2^i [i odd])ᵢ` — `Q P = 0`, but there is no `u` with `u P = P` and
  `Q u = 0` (`not_split_completion`): `span {P}` is not projective, so `R̂` is not Rickart and not
  semihereditary.

Everything is read off at a finite level `R ⧸ 2ⁿ` and a single coordinate `i`, using only that
level `1` of a Cauchy representative is eventually constant (its parity then fixes the parity of
every level at large `i`). -/

namespace DartLean

namespace R_100209

/-! ### Building elements of `R_168` coordinatewise -/

/-- A coordinatewise binary function of two eventually constant sequences is eventually
constant. -/
theorem mem_of_map₂ (Φ : ℤ → ℤ → ℤ) (a b : R_168) :
    (fun i => Φ (a.val i) (b.val i)) ∈ evConstIntSubring := by
  obtain ⟨ca, Na, ha⟩ := mem_evConstIntSubring.mp a.property
  obtain ⟨cb, Nb, hb⟩ := mem_evConstIntSubring.mp b.property
  exact mem_evConstIntSubring.mpr ⟨Φ ca cb, max Na Nb, fun i hi => by
    rw [ha i (le_trans (le_max_left _ _) hi), hb i (le_trans (le_max_right _ _) hi)]⟩

/-- The sequence `i ↦ Φ (a i) (b i)` as an element of `R_168`. -/
def map₂ (Φ : ℤ → ℤ → ℤ) (a b : R_168) : R_168 := ⟨_, mem_of_map₂ Φ a b⟩

@[simp] theorem map₂_apply (Φ : ℤ → ℤ → ℤ) (a b : R_168) (i : ℕ) :
    (map₂ Φ a b).val i = Φ (a.val i) (b.val i) := rfl

@[simp] theorem mul_apply (a b : R_168) (i : ℕ) : (a * b).val i = a.val i * b.val i := rfl
@[simp] theorem add_apply (a b : R_168) (i : ℕ) : (a + b).val i = a.val i + b.val i := rfl
@[simp] theorem sub_apply (a b : R_168) (i : ℕ) : (a - b).val i = a.val i - b.val i := rfl
@[simp] theorem one_apply (i : ℕ) : (1 : R_168).val i = 1 := rfl
@[simp] theorem zero_apply (i : ℕ) : (0 : R_168).val i = 0 := rfl

theorem ext' {a b : R_168} (h : ∀ i, a.val i = b.val i) : a = b := Subtype.ext (funext h)

/-! ### `R_168` is Bézout and Rickart -/

/-- **`R_168` is Bézout**: `(a, b) = (gcd a b)` coordinatewise. -/
theorem isBezout : IsBezout R_168 := by
  refine (IsBezout.iff_span_pair_isPrincipal).mpr fun a b => ⟨⟨map₂ (fun x y => (Int.gcd x y : ℤ)) a b,
    le_antisymm ?_ ?_⟩⟩
  · rw [Ideal.span_le]
    rintro z (rfl | rfl)
    · refine Ideal.mem_span_singleton'.mpr ⟨map₂ (fun x y => x / (Int.gcd x y : ℤ)) z b, ?_⟩
      exact ext' fun i => by simp [Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)]
    · refine Ideal.mem_span_singleton'.mpr ⟨map₂ (fun x y => y / (Int.gcd x y : ℤ)) a z, ?_⟩
      exact ext' fun i => by simp [Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)]
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_span_pair]
    exact ⟨map₂ Int.gcdA a b, map₂ Int.gcdB a b, ext' fun i => by
      simp [Int.gcd_eq_gcd_ab (a.val i) (b.val i)]; ring⟩

/-- **`R_168` is Rickart**, elementwise: `e = 1_{a ≠ 0}` has `(1 - e) a = 0` and is killed by
`ann a`. -/
theorem rickart_elem (x : R_168) : ∃ e : R_168, (1 - e) * x = 0 ∧ ∀ y, y * x = 0 → y * e = 0 := by
  classical
  refine ⟨map₂ (fun y _ => if y = 0 then 0 else 1) x x, ext' fun i => ?_, fun y hy => ext' fun i => ?_⟩
  · simp only [mul_apply, sub_apply, one_apply, zero_apply, map₂_apply]
    split_ifs with h <;> simp [h]
  · have := congrArg (fun z : R_168 => z.val i) hy
    simp only [mul_apply, zero_apply, map₂_apply] at this ⊢
    split_ifs with h
    · simp
    · simpa [h] using this

/-- The elementwise Rickart condition gives `P_72` (the annihilator of `x` is complemented by
`span {e}`). -/
theorem P_72_of {A : Type*} [CommRing A]
    (h : ∀ x : A, ∃ e : A, (1 - e) * x = 0 ∧ ∀ y, y * x = 0 → y * e = 0) : P_72.left A := by
  intro x
  obtain ⟨e, h1, h2⟩ := h x
  have hee : e * e = e := by
    have := h2 (1 - e) h1
    linear_combination (-1 : A) * this
  refine ⟨Ideal.span {e}, ?_⟩
  constructor
  · rw [Submodule.disjoint_def]
    intro y hy hy'
    rw [LinearMap.mem_ker, LinearMap.mulRight_apply] at hy
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hy'
    have := h2 _ hy
    rw [mul_assoc, hee] at this
    exact this
  · rw [codisjoint_iff, eq_top_iff]
    intro z _
    refine Submodule.mem_sup.mpr ⟨z * (1 - e), ?_, z * e, Ideal.mem_span_singleton'.mpr ⟨z, rfl⟩,
      by ring⟩
    rw [LinearMap.mem_ker, LinearMap.mulRight_apply, mul_assoc, h1, mul_zero]

/-! ### The ideal `(2)` and its powers -/

/-- The constant sequence `2`. -/
def two : R_168 := ⟨fun _ => 2, mem_evConstIntSubring.mpr ⟨2, 0, fun _ _ => rfl⟩⟩

/-- The ideal `(2)` of `R_168`. -/
def I2 : Ideal R_168 := Ideal.span {two}

theorem I2_ne_top : I2 ≠ ⊤ := by
  intro h
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (h ▸ Submodule.mem_top : (1 : R_168) ∈ I2)
  have := congrArg (fun z : R_168 => z.val 0) hc
  simp only [mul_apply, one_apply] at this
  change c.val 0 * 2 = 1 at this
  omega

theorem pow_two_apply (n i : ℕ) : (two ^ n).val i = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, mul_apply, ih, pow_succ]; rfl

theorem mem_I2_pow {n : ℕ} {x : R_168} : x ∈ I2 ^ n ↔ ∀ i, (2 : ℤ) ^ n ∣ x.val i := by
  rw [I2, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨c, rfl⟩ i
    rw [mul_apply, pow_two_apply]
    exact dvd_mul_left _ _
  · intro h
    refine ⟨map₂ (fun y _ => y / 2 ^ n) x x, ext' fun i => ?_⟩
    rw [mul_apply, pow_two_apply, map₂_apply, Int.ediv_mul_cancel (h i)]

theorem mem_smul_top_iff {n : ℕ} {x : R_168} :
    x ∈ (I2 ^ n • ⊤ : Submodule R_168 R_168) ↔ ∀ i, (2 : ℤ) ^ n ∣ x.val i := by
  rw [← mem_I2_pow]; simp

/-! ### Truncated sequences and their limits in `R̂` -/

/-- The truncation of `v` to the coordinates `< n`. -/
def trunc (v : ℕ → ℤ) (n : ℕ) : R_168 :=
  ⟨fun i => if i < n then v i else 0, mem_evConstIntSubring.mpr ⟨0, n, fun i hi => by
    simp [show ¬ i < n by omega]⟩⟩

theorem trunc_apply (v : ℕ → ℤ) (n i : ℕ) : (trunc v n).val i = if i < n then v i else 0 := rfl

/-- The limit in `R̂` of the truncations of `v`, provided `2^i ∣ v i`. -/
noncomputable def lim (v : ℕ → ℤ) (hv : ∀ i, (2 : ℤ) ^ i ∣ v i) : AdicCompletion I2 R_168 :=
  AdicCompletion.mk _ _ (AdicCompletion.AdicCauchySequence.mk _ _ (trunc v) fun n => by
    rw [SModEq.sub_mem, mem_smul_top_iff]
    intro i
    rw [sub_apply, trunc_apply, trunc_apply]
    by_cases h : i = n
    · subst h; simpa using (hv i).neg_right
    · by_cases h' : i < n
      · simp [h', show i < n + 1 by omega]
      · simp [h', show ¬ i < n + 1 by omega])

/-! ### Reading an identity of `R̂` at one level and one coordinate -/

/-- If `a = b` in `R̂` and both are given by Cauchy representatives, then at every level `n` and
every coordinate `i` the representatives agree modulo `2ⁿ`. -/
theorem dvd_of_eq {s t : AdicCompletion.AdicCauchySequence I2 R_168}
    (h : AdicCompletion.mk _ _ s = AdicCompletion.mk _ _ t) (n i : ℕ) :
    (2 : ℤ) ^ n ∣ (s.val n).val i - (t.val n).val i := by
  have := congrArg (AdicCompletion.evalₐ I2 n) h
  rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk, Ideal.Quotient.eq] at this
  exact mem_I2_pow.mp this i

/-- Level `n` and level `1` of a Cauchy sequence have the same parity at every coordinate. -/
theorem parity (s : AdicCompletion.AdicCauchySequence I2 R_168) {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    (2 : ℤ) ∣ (s.val 1).val i - (s.val n).val i := by
  have := s.property hn
  rw [SModEq.sub_mem, mem_smul_top_iff] at this
  simpa using this i

theorem mk_mul (s t : AdicCompletion.AdicCauchySequence I2 R_168) :
    AdicCompletion.mk _ _ s * AdicCompletion.mk _ _ t = AdicCompletion.mk _ _ (s * t) := rfl

theorem mk_one_sub (s : AdicCompletion.AdicCauchySequence I2 R_168) :
    1 - AdicCompletion.mk _ _ s = AdicCompletion.mk _ _ (1 - s) := rfl

@[simp] theorem cauchy_mul_val (s t : AdicCompletion.AdicCauchySequence I2 R_168) (n : ℕ) :
    (s * t).val n = s.val n * t.val n := rfl

@[simp] theorem cauchy_one_sub_val (s : AdicCompletion.AdicCauchySequence I2 R_168) (n : ℕ) :
    (1 - s).val n = 1 - s.val n := rfl

@[simp] theorem cauchy_zero_val (n : ℕ) :
    (0 : AdicCompletion.AdicCauchySequence I2 R_168).val n = 0 := rfl

theorem lim_eq (v : ℕ → ℤ) (hv : ∀ i, (2 : ℤ) ^ i ∣ v i) :
    ∃ s : AdicCompletion.AdicCauchySequence I2 R_168, lim v hv = AdicCompletion.mk _ _ s ∧
      ∀ n, s.val n = trunc v n := ⟨_, rfl, fun _ => rfl⟩

/-- A key divisibility fact: `2^{k+1} ∣ X 2^{k+1} - s 2^k` forces `s` even. -/
theorem two_dvd_of_dvd {k : ℕ} {X s : ℤ} (h : (2 : ℤ) ^ (k + 1) ∣ X * 2 ^ (k + 1) - s * 2 ^ k) :
    (2 : ℤ) ∣ s := by
  have h' : (2 : ℤ) ^ k * 2 ∣ s * 2 ^ k := by
    have := (dvd_sub (dvd_mul_left ((2 : ℤ) ^ (k + 1)) X) h)
    rw [sub_sub_cancel, pow_succ] at this; exact this
  rw [mul_comm s] at h'
  exact (mul_dvd_mul_iff_left (pow_ne_zero k two_ne_zero)).mp h'

theorem two_dvd_of_pow_dvd {k : ℕ} {s : ℤ} (h : (2 : ℤ) ^ (k + 1) ∣ s * 2 ^ k) : (2 : ℤ) ∣ s := by
  rw [pow_succ, mul_comm s] at h
  exact (mul_dvd_mul_iff_left (pow_ne_zero k two_ne_zero)).mp h

/-! ### `R̂` is not arithmetical -/

/-- `F = (2^{2i+1})ᵢ`. -/
def vF : ℕ → ℤ := fun i => 2 ^ (2 * i + 1)
/-- `G = (2^{2i + 2 (i mod 2)})ᵢ`. -/
def vG : ℕ → ℤ := fun i => 2 ^ (2 * i + 2 * (i % 2))

theorem hvF : ∀ i, (2 : ℤ) ^ i ∣ vF i := fun i => pow_dvd_pow 2 (by omega)
theorem hvG : ∀ i, (2 : ℤ) ^ i ∣ vG i := fun i => pow_dvd_pow 2 (by omega)

/-- **The completion is not arithmetical**: there is no `r` with `r F ∈ (G)` and
`(1 - r) G ∈ (F)`.  Near `∞`, `r` is a unit or `1 - r` is (level `1` is eventually constant), and
`v(F) < v(G)` at odd coordinates while `v(G) < v(F)` at even ones. -/
theorem not_arith_completion : ¬ ∀ a b : AdicCompletion I2 R_168,
    ∃ r, r * a ∈ Ideal.span {b} ∧ (1 - r) * b ∈ Ideal.span {a} := by
  intro H
  obtain ⟨r, hr1, hr2⟩ := H (lim vF hvF) (lim vG hvG)
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.mp hr1
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp hr2
  obtain ⟨sr, rfl⟩ := AdicCompletion.mk_surjective I2 R_168 r
  obtain ⟨sx, rfl⟩ := AdicCompletion.mk_surjective I2 R_168 x
  obtain ⟨sy, rfl⟩ := AdicCompletion.mk_surjective I2 R_168 y
  obtain ⟨c, N, hN⟩ := mem_evConstIntSubring.mp (sr.val 1).property
  rw [lim, lim, mk_mul, mk_mul] at hx
  rw [lim, lim, mk_one_sub, mk_mul, mk_mul] at hy
  by_cases hc : (2 : ℤ) ∣ c
  · -- `1 - r` is a unit near `∞`; look at an even coordinate, where `v(G) < v(F)`.
    set i := 2 * N
    have key := dvd_of_eq hy (2 * i + 1) i
    have hi : i < 2 * i + 1 := by omega
    simp only [cauchy_mul_val, cauchy_one_sub_val, mul_apply, sub_apply, one_apply] at key
    change (2 : ℤ) ^ (2 * i + 1) ∣ (sy.val (2 * i + 1)).val i * (if i < 2 * i + 1 then vF i else 0) -
      (1 - (sr.val (2 * i + 1)).val i) * (if i < 2 * i + 1 then vG i else 0) at key
    rw [ite_eq_left hi, ite_eq_left hi, vF, vG, show i % 2 = 0 by omega] at key
    have h2 := two_dvd_of_pow_dvd (k := 2 * i) (s := 2 * (sy.val (2 * i + 1)).val i -
      (1 - (sr.val (2 * i + 1)).val i)) (by convert key using 1; ring)
    have hp := parity sr (n := 2 * i + 1) (by omega) i
    rw [hN i (by omega)] at hp
    omega
  · -- `r` is a unit near `∞`; look at an odd coordinate, where `v(F) < v(G)`.
    set i := 2 * N + 1
    have key := dvd_of_eq hx (2 * i + 2) i
    have hi : i < 2 * i + 2 := by omega
    simp only [cauchy_mul_val, mul_apply] at key
    change (2 : ℤ) ^ (2 * i + 2) ∣ (sx.val (2 * i + 2)).val i * (if i < 2 * i + 2 then vG i else 0) -
      (sr.val (2 * i + 2)).val i * (if i < 2 * i + 2 then vF i else 0) at key
    rw [ite_eq_left hi, ite_eq_left hi, vF, vG, show i % 2 = 1 by omega] at key
    have h2 := two_dvd_of_pow_dvd (k := 2 * i + 1) (s := 2 * (sx.val (2 * i + 2)).val i -
      (sr.val (2 * i + 2)).val i) (by convert key using 1; ring)
    have hp := parity sr (n := 2 * i + 2) (by omega) i
    rw [hN i (by omega)] at hp
    omega

/-- In a commutative ring with distributive ideal lattice, every pair `a, b` admits `r` with
`r a ∈ (b)` and `(1 - r) b ∈ (a)` (one direction of Jensen's criterion). -/
theorem arith_of_P_104 {A : Type*} [CommRing A] (h : P_104.left A) (a b : A) :
    ∃ r, r * a ∈ Ideal.span {b} ∧ (1 - r) * b ∈ Ideal.span {a} := by
  have hd := h (Ideal.span {a}) (Ideal.span {b}) (Ideal.span {a - b})
  have ha : a ∈ Ideal.span {a} ⊓ (Ideal.span {b} ⊔ Ideal.span {a - b}) :=
    ⟨Ideal.mem_span_singleton_self a, Submodule.mem_sup.mpr ⟨b, Ideal.mem_span_singleton_self b,
      a - b, Ideal.mem_span_singleton_self _, by ring⟩⟩
  rw [hd] at ha
  obtain ⟨u, ⟨-, hub⟩, w, ⟨hwa, hwab⟩, huw⟩ := Submodule.mem_sup.mp ha
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hwab
  refine ⟨1 - t, ?_, ?_⟩
  · have : (1 - t) * a = u - t * b := by linear_combination (-1 : A) * huw
    rw [this]
    exact sub_mem hub (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self b))
  · have : (1 - (1 - t)) * b = t * a - t * (a - b) := by ring
    rw [this]
    exact sub_mem (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self a)) hwa


/-! ### `R̂` is not semihereditary -/

/-- `P = (2^i [i even])ᵢ`. -/
def vP : ℕ → ℤ := fun i => if i % 2 = 0 then 2 ^ i else 0
/-- `Q = (2^i [i odd])ᵢ`. -/
def vQ : ℕ → ℤ := fun i => if i % 2 = 0 then 0 else 2 ^ i

theorem hvP : ∀ i, (2 : ℤ) ^ i ∣ vP i := fun i => by unfold vP; split_ifs <;> simp
theorem hvQ : ∀ i, (2 : ℤ) ^ i ∣ vQ i := fun i => by unfold vQ; split_ifs <;> simp

/-- If the principal ideal `(f)` is projective, then the surjection `r ↦ r f` splits: some `u`
has `u f = f` and is killed by `ann f`. -/
theorem split_of_P_71 {A : Type*} [CommRing A] (h : P_71.left A) (f : A) :
    ∃ u : A, u * f = f ∧ ∀ g, g * f = 0 → g * u = 0 := by
  have hproj := h (Ideal.span {f}) (Submodule.fg_span_singleton f)
  let f' : Ideal.span {f} := ⟨f, Ideal.mem_span_singleton_self f⟩
  let π : A →ₗ[A] Ideal.span {f} := LinearMap.toSpanSingleton A _ f'
  have hπ : Function.Surjective π := by
    rintro ⟨y, hy⟩
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    exact ⟨a, Subtype.ext (by simp [π, f'])⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
  refine ⟨s f', ?_, fun g hg => ?_⟩
  · have := congrArg Subtype.val (LinearMap.congr_fun hs f')
    simpa [π, f'] using this
  · have h0 : g • f' = 0 := Subtype.ext (by simpa [f'] using hg)
    have := congrArg s h0
    rw [map_smul, map_zero] at this
    simpa using this

/-- **The completion is not semihereditary**: `(P)` is not projective, since `Q P = 0` yet no
`u` has `u P = P` and `Q u = 0` (such a `u` would be odd at large even coordinates and even at
large odd ones). -/
theorem not_split_completion : ¬ ∀ f : AdicCompletion I2 R_168,
    ∃ u, u * f = f ∧ ∀ g, g * f = 0 → g * u = 0 := by
  intro h
  obtain ⟨u, hu1, hu2⟩ := h (lim vP hvP)
  have hQP : lim vQ hvQ * lim vP hvP = 0 := by
    rw [lim, lim, mk_mul, ← map_zero (AdicCompletion.mk I2 R_168)]
    congr 1
    refine Subtype.ext (funext fun n => ext' fun i => ?_)
    change (if i < n then vQ i else 0) * (if i < n then vP i else 0) = 0
    unfold vQ vP
    split_ifs <;> simp
  have hu2 := hu2 _ hQP
  obtain ⟨su, rfl⟩ := AdicCompletion.mk_surjective I2 R_168 u
  obtain ⟨c, N, hN⟩ := mem_evConstIntSubring.mp (su.val 1).property
  rw [lim, mk_mul] at hu1
  rw [lim, mk_mul, ← map_zero (AdicCompletion.mk I2 R_168)] at hu2
  by_cases hc : (2 : ℤ) ∣ c
  · set i := 2 * N
    have key := dvd_of_eq hu1 (i + 1) i
    simp only [cauchy_mul_val, mul_apply] at key
    change (2 : ℤ) ^ (i + 1) ∣ (su.val (i + 1)).val i * (if i < i + 1 then vP i else 0) -
      (if i < i + 1 then vP i else 0) at key
    rw [ite_eq_left (by omega), vP, ite_eq_left (by omega)] at key
    have h2 := two_dvd_of_pow_dvd (k := i) (s := (su.val (i + 1)).val i - 1)
      (by convert key using 1; ring)
    have hp := parity su (n := i + 1) (by omega) i
    rw [hN i (by omega)] at hp
    omega
  · set i := 2 * N + 1
    have key := dvd_of_eq hu2 (i + 1) i
    simp only [cauchy_mul_val, mul_apply, cauchy_zero_val, zero_apply] at key
    change (2 : ℤ) ^ (i + 1) ∣ (if i < i + 1 then vQ i else 0) * (su.val (i + 1)).val i - 0 at key
    rw [ite_eq_left (by omega), vQ, ite_eq_right (by omega)] at key
    have h2 := two_dvd_of_pow_dvd (k := i) (s := (su.val (i + 1)).val i)
      (by convert key using 1; ring)
    have hp := parity su (n := i + 1) (by omega) i
    rw [hN i (by omega)] at hp
    omega

/-! ### Universe-lifted packaging -/

section ULift

universe u

theorem isBezout_ulift : IsBezout (ULift.{u} R_168) :=
  haveI := isBezout
  IsBezout.of_bijective (ULift.ringEquiv.symm : R_168 ≃+* ULift.{u} R_168).toRingHom
    (RingEquiv.bijective _)

theorem P_72_ulift : P_72.left (ULift.{u} R_168) := P_72_of fun x => by
  obtain ⟨e, h1, h2⟩ := rickart_elem x.down
  exact ⟨ULift.up e, ULift.ext h1, fun y hy =>
    ULift.ext (h2 y.down (congrArg ULift.down hy))⟩

theorem not_P_104_ulift : ¬ P_104.left (ULift.{u} (AdicCompletion I2 R_168)) := fun h =>
  not_arith_completion fun a b => by
    obtain ⟨r, h1, h2⟩ := arith_of_P_104 h (ULift.up a) (ULift.up b)
    obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.mp h1
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp h2
    exact ⟨r.down, Ideal.mem_span_singleton'.mpr ⟨x.down, congrArg ULift.down hx⟩,
      Ideal.mem_span_singleton'.mpr ⟨y.down, congrArg ULift.down hy⟩⟩

theorem not_P_71_ulift : ¬ P_71.left (ULift.{u} (AdicCompletion I2 R_168)) := fun h =>
  not_split_completion fun f => by
    obtain ⟨v, h1, h2⟩ := split_of_P_71 h (ULift.up f)
    exact ⟨v.down, congrArg ULift.down h1, fun g hg =>
      congrArg ULift.down (h2 (ULift.up g) (ULift.ext hg))⟩

end ULift

end R_100209

end DartLean
