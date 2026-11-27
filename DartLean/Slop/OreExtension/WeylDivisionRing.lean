module

public import DartLean.Slop.OreExtension.DiffPolyCoeffDeriv
public import DartLean.Slop.Localization.GoldieQuotient
public import DartLean.Slop.Rings.R_101715.StepData
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.CharP.Algebra

@[expose] public section

/-! # The first Weyl algebra `A₁(D) = D[y][z; d/dy]` over a division ring `D`

General `DiffPoly` results (any coefficient ring `k`):

* `DiffPoly.isNoetherianRing`: **Hilbert basis theorem** — `k[x; d]` is left Noetherian when `k`
  is (via the leading-coefficient left ideals `DiffPoly.lcIdeal I n`).
* `DiffPoly.isSimpleRing_of_central`: `k[x; d]` is simple for `k` a (noncommutative) domain of
  characteristic `0` with a **central** `b` such that `d b ≠ 0`, and no nonzero proper `d`-stable
  two-sided ideal (generalizes `DiffPoly.isSimpleRing_of_comm`).
* `WeylDiv.isNoetherianRing_polynomial`: `k[X]` (Mathlib's `Polynomial`, `k` noncommutative) is
  left Noetherian when `k` is, as a quotient of `k[x; 0]`.

For a division ring `D` of characteristic `0`, `WeylDiv.A1 D := DiffPoly (d/dy on D[y])` is a
simple (`WeylDiv.isSimpleRing`) left Noetherian domain, hence left Ore (`WeylDiv.oreSet`), and
`DartLean.R_101715.weylStep` packages it as a `StepData`.  The convention is `z y = y z + 1`.
-/

namespace DartLean

universe u

namespace DiffPoly

variable {k : Type u} [Ring k] {d : RingDerivation k}

theorem degLe_sub {f g : DiffPoly d} {n : ℕ} (hf : DegLe d f n) (hg : DegLe d g n) :
    DegLe d (f - g) n := suppLe_sub hf hg

theorem eq_of_degLe_of_coeff {f g : DiffPoly d} {N : ℕ} (hf : DegLe d f N) (hg : DegLe d g N)
    (h : ∀ i : Fin (N + 1), coeff d f i = coeff d g i) : f = g :=
  ext_coeff fun j => by
    rcases le_or_gt j N with hj | hj
    · exact h ⟨j, by omega⟩
    · rw [degLe_iff.mp hf j hj, degLe_iff.mp hg j hj]

/-! ### The Hilbert basis theorem for `k[x; d]` -/

/-- The `n`-th coefficients of the degree-`≤ n` elements of a left ideal `I`. -/
def lcIdeal (I : Ideal (DiffPoly d)) (n : ℕ) : Ideal k where
  carrier := {c | ∃ f ∈ I, DegLe d f n ∧ coeff d f n = c}
  add_mem' := by
    rintro _ _ ⟨f, hf, hfd, rfl⟩ ⟨g, hg, hgd, rfl⟩
    exact ⟨f + g, I.add_mem hf hg, degLe_add hfd hgd, rfl⟩
  zero_mem' := ⟨0, I.zero_mem, fun _ _ => rfl, rfl⟩
  smul_mem' := by
    rintro c _ ⟨f, hf, hfd, rfl⟩
    refine ⟨C d c * f, I.mul_mem_left _ hf, by simpa using degLe_mul (degLe_C (d := d) c) hfd, ?_⟩
    rw [coeff_C_mul]; rfl

theorem lcIdeal_mono (I : Ideal (DiffPoly d)) : Monotone (lcIdeal I) := by
  refine monotone_nat_of_le_succ fun n c ⟨f, hf, hfd, hfc⟩ => ?_
  refine ⟨X d ^ 1 * f, I.mul_mem_left _ hf, ?_, ?_⟩
  · have := degLe_mul (degLe_X_pow (d := d) 1) hfd
    rwa [add_comm] at this
  · rw [add_comm n 1, coeff_mul_top (degLe_X_pow 1) hfd, coeff_X_pow_self, one_mul, hfc]

/-- The coefficient vectors `(f₀, …, f_N)` of the degree-`≤ N` elements of `I`. -/
def lowVecs (I : Ideal (DiffPoly d)) (N : ℕ) : Submodule k (Fin (N + 1) → k) where
  carrier := {v | ∃ f ∈ I, DegLe d f N ∧ ∀ i : Fin (N + 1), coeff d f i = v i}
  add_mem' := by
    rintro _ _ ⟨f, hf, hfd, hfv⟩ ⟨g, hg, hgd, hgv⟩
    exact ⟨f + g, I.add_mem hf hg, degLe_add hfd hgd, fun i => by
      rw [coeff_add_eq, hfv, hgv]; rfl⟩
  zero_mem' := ⟨0, I.zero_mem, fun _ _ => rfl, fun _ => rfl⟩
  smul_mem' := by
    rintro c _ ⟨f, hf, hfd, hfv⟩
    exact ⟨C d c * f, I.mul_mem_left _ hf, by simpa using degLe_mul (degLe_C (d := d) c) hfd,
      fun i => by rw [coeff_C_mul, hfv]; rfl⟩

/-- **Hilbert basis theorem for `k[x; d]`**: it is left Noetherian when `k` is.

For a left ideal `I`, the leading-coefficient ideals `lcIdeal I n` increase (multiply by `x`), so
stabilize at some `N`.  The degree-`≤ N` part of `I` is finitely generated (its coefficient
vectors form a submodule of `k^{N+1}`), and it generates `I`: an element of degree `n + 1 > N` is
reduced by `x^{n+1-N} g` with `g ∈ I` of degree `≤ N` and the same leading coefficient. -/
theorem isNoetherianRing [IsNoetherianRing k] : IsNoetherianRing (DiffPoly d) := by
  classical
  refine ⟨fun I => ?_⟩
  obtain ⟨N, hN⟩ :=
    (monotone_stabilizes_iff_noetherian.mpr inferInstance) ⟨lcIdeal I, lcIdeal_mono I⟩
  simp only [OrderHom.coe_mk] at hN
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian (lowVecs I N)
  have hTmem : ∀ v ∈ T, ∃ f ∈ I, DegLe d f N ∧ ∀ i : Fin (N + 1), coeff d f i = v i :=
    fun v hv => (hT ▸ Submodule.subset_span hv : v ∈ lowVecs I N)
  choose! F hFI hFd hFv using hTmem
  set G : Finset (DiffPoly d) := T.image F
  have hlow : ∀ v ∈ Submodule.span k (T : Set (Fin (N + 1) → k)),
      ∃ g ∈ Ideal.span (G : Set (DiffPoly d)), DegLe d g N ∧
        ∀ i : Fin (N + 1), coeff d g i = v i := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      exact ⟨F v, Ideal.subset_span (Finset.mem_image_of_mem F hv), hFd v hv, hFv v hv⟩
    | zero => exact ⟨0, Ideal.zero_mem _, fun _ _ => rfl, fun _ => rfl⟩
    | add v w _ _ hv hw =>
      obtain ⟨g, hg, hgd, hgv⟩ := hv
      obtain ⟨h, hh, hhd, hhv⟩ := hw
      exact ⟨g + h, Ideal.add_mem _ hg hh, degLe_add hgd hhd, fun i => by
        rw [coeff_add_eq, hgv, hhv]; rfl⟩
    | smul c v _ hv =>
      obtain ⟨g, hg, hgd, hgv⟩ := hv
      exact ⟨C d c * g, Ideal.mul_mem_left _ _ hg,
        by simpa using degLe_mul (degLe_C (d := d) c) hgd, fun i => by
          rw [coeff_C_mul, hgv]; rfl⟩
  have hbase : ∀ f ∈ I, DegLe d f N → f ∈ Ideal.span (G : Set (DiffPoly d)) := by
    intro f hf hfd
    have hv : (fun i : Fin (N + 1) => coeff d f i) ∈ Submodule.span k (T : Set _) := by
      rw [hT]; exact ⟨f, hf, hfd, fun _ => rfl⟩
    obtain ⟨g, hg, hgd, hgv⟩ := hlow _ hv
    rwa [eq_of_degLe_of_coeff hfd hgd fun i => (hgv i).symm]
  have key : ∀ n, ∀ f ∈ I, DegLe d f n → f ∈ Ideal.span (G : Set (DiffPoly d)) := by
    intro n
    induction n with
    | zero => exact fun f hf hfd => hbase f hf (degLe_mono hfd (Nat.zero_le _))
    | succ n ih =>
      intro f hf hfd
      by_cases hnN : n + 1 ≤ N
      · exact hbase f hf (degLe_mono hfd hnN)
      have hc : coeff d f (n + 1) ∈ lcIdeal I N := by
        rw [hN (n + 1) (by omega)]
        exact ⟨f, hf, hfd, rfl⟩
      obtain ⟨g, hg, hgd, hgc⟩ := hc
      obtain ⟨m, hm⟩ : ∃ m, m + N = n + 1 := ⟨n + 1 - N, by omega⟩
      have hXg : DegLe d (X d ^ m * g) (n + 1) := by
        have := degLe_mul (degLe_X_pow (d := d) m) hgd
        rwa [hm] at this
      have hXgc : coeff d (X d ^ m * g) (n + 1) = coeff d f (n + 1) := by
        rw [← hgc, ← hm, coeff_mul_top (degLe_X_pow m) hgd, coeff_X_pow_self, one_mul]
      have hf'd : DegLe d (f - X d ^ m * g) n := by
        intro j hj
        rcases eq_or_ne j (n + 1) with rfl | hne
        · change coeff d (f - X d ^ m * g) (n + 1) = 0
          rw [coeff_sub_eq, hXgc, sub_self]
        · exact degLe_sub hfd hXg j (by omega)
      have h' := ih _ (I.sub_mem hf (Ideal.mul_mem_left I _ hg)) hf'd
      have hfeq : f = (f - X d ^ m * g) + X d ^ m * g := by abel
      rw [hfeq]
      exact Ideal.add_mem _ h' (Ideal.mul_mem_left _ _ (hbase g hg hgd))
  refine ⟨G, le_antisymm ?_ fun f hf => ?_⟩
  · rw [Ideal.span_le]
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    exact hFI v hv
  · rcases eq_or_ne f 0 with rfl | hf0
    · exact Ideal.zero_mem _
    · obtain ⟨n, hn, -⟩ := exists_degLe_coeff_ne_zero hf0
      exact key n f hf hn

/-! ### Simplicity over a noncommutative base with a central non-constant -/

/-- **`k[x; d]` is simple** for `k` a domain of characteristic `0` having a **central** element `b`
with `d b ≠ 0`, and no nonzero proper `d`-stable two-sided ideal.  Same proof as
`isSimpleRing_of_comm`, commuting only with the central `b`. -/
theorem isSimpleRing_of_central [IsDomain k] [CharZero k] (d : RingDerivation k) (b : k)
    (hbc : ∀ a, a * b = b * a) (hb : d b ≠ 0)
    (hstable : ∀ J : TwoSidedIdeal k, J ≠ ⊥ → (∀ a ∈ J, d a ∈ J) → J = ⊤) :
    IsSimpleRing (DiffPoly d) := by
  classical
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => ?_
  rw [or_iff_not_imp_left, ← I.one_mem_iff]
  intro hI
  obtain ⟨x, hxI, hx0⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hI)
  have hx0' : x ≠ 0 := fun hc => hx0 (hc ▸ TwoSidedIdeal.zero_mem _)
  have hex : ∃ n, ∃ f, f ∈ I ∧ f ≠ 0 ∧ DegLe d f n := by
    obtain ⟨n, hn, -⟩ := exists_degLe_coeff_ne_zero hx0'
    exact ⟨n, x, hxI, hx0', hn⟩
  obtain ⟨f, hfI, hf0, hfdeg⟩ := Nat.find_spec hex
  have hmin : ∀ h ∈ I, h ≠ 0 → ∀ m, DegLe d h m → Nat.find hex ≤ m :=
    fun h hhI hh0 m hm => Nat.find_min' hex ⟨h, hhI, hh0, hm⟩
  set n := Nat.find hex with hn
  clear_value n
  have hlc : coeff d f n ≠ 0 := by
    intro hc
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      exact hf0 (eq_zero_of_suppLe_zero hfdeg hc)
    · have hdeg' : DegLe d f (n - 1) := by
        intro j hj
        rcases eq_or_ne j n with rfl | hne
        · exact hc
        · exact hfdeg j (by omega)
      have := hmin f hfI hf0 (n - 1) hdeg'
      omega
  -- step A: `n = 0`
  have hn0 : n = 0 := by
    by_contra hne
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hdegL : DegLe d (f * C d b) (m + 1) := by
      simpa using degLe_mul hfdeg (degLe_C (d := d) b)
    have hdegR : DegLe d (C d b * f) (m + 1) := by
      simpa using degLe_mul (degLe_C (d := d) b) hfdeg
    have htopL : coeff d (f * C d b) (m + 1) = coeff d f (m + 1) * b := by
      have h := coeff_mul_top hfdeg (degLe_C (d := d) b)
      rw [Nat.add_zero] at h
      rw [h, coeff_C, ite_eq_left rfl]
    have hcomm : f * C d b = C d b * f := by
      have hmem : f * C d b - C d b * f ∈ I :=
        I.sub_mem (I.mul_mem_right _ _ hfI) (I.mul_mem_left _ _ hfI)
      have hdeg : DegLe d (f * C d b - C d b * f) m := by
        intro j hj
        change coeff d (f * C d b - C d b * f) j = 0
        rcases eq_or_ne j (m + 1) with rfl | hne
        · rw [coeff_sub_eq, htopL, coeff_C_mul, hbc, sub_self]
        · exact suppLe_sub hdegL hdegR j (by omega)
      by_contra hne0
      have := hmin _ hmem (sub_ne_zero.mpr hne0) m hdeg
      omega
    -- the `xᵐ`-coefficient
    set lc := coeff d f (m + 1)
    set g := f - C d lc * X d ^ (m + 1) with hg
    have hXtop : coeff d (X d ^ (m + 1) : DiffPoly d) (m + 1) = 1 := coeff_X_pow_self _
    have hXpred : coeff d (X d ^ (m + 1) : DiffPoly d) m = 0 := by
      rw [X_pow, coeff_monomial, ite_eq_right (by omega)]
    have hCX : ∀ j, coeff d (C d lc * X d ^ (m + 1)) j = lc * coeff d (X d ^ (m + 1)) j :=
      fun j => coeff_C_mul _ _ _
    have hlow : DegLe d g m := by
      intro j hj
      change coeff d (f - C d lc * X d ^ (m + 1)) j = 0
      rw [coeff_sub_eq, hCX]
      rcases eq_or_ne j (m + 1) with rfl | hne
      · rw [hXtop, mul_one, sub_self]
      · rw [degLe_iff.mp hfdeg j (by omega),
          degLe_iff.mp (degLe_X_pow (d := d) (m + 1)) j (by omega), mul_zero, sub_zero]
    have hgm : coeff d g m = coeff d f m := by
      rw [hg, coeff_sub_eq, hCX, hXpred, mul_zero, sub_zero]
    have hL : coeff d (f * C d b) m = lc * ((m + 1) • d b) + coeff d f m * b := by
      have hsplit : f * C d b = C d lc * (X d ^ (m + 1) * C d b) + g * C d b := by
        rw [hg]; noncomm_ring
      have h2 : coeff d (g * C d b) m = coeff d g m * b := by
        have h := coeff_mul_top hlow (degLe_C (d := d) b)
        rw [Nat.add_zero] at h
        rw [h, coeff_C, ite_eq_left rfl]
      rw [hsplit, coeff_add_eq, coeff_C_mul, coeff_X_pow_mul_C_pred, h2, hgm]
    have hR : coeff d (C d b * f) m = b * coeff d f m := coeff_C_mul _ _ _
    have key : lc * ((m + 1) • d b) = 0 := by
      have := hL
      rw [hcomm, hR, ← hbc] at this
      exact add_eq_right.mp this.symm
    rw [nsmul_eq_mul] at key
    rcases mul_eq_zero.mp key with h | h
    · exact hlc h
    · rcases mul_eq_zero.mp h with h' | h'
      · exact (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)) h'
      · exact hb h'
  subst hn0
  have hfC : f = C d (coeff d f 0) := eq_C_of_degLe_zero hfdeg
  let J : TwoSidedIdeal k := TwoSidedIdeal.mk' {a | C d a ∈ I}
    (by change C d 0 ∈ I; rw [map_zero]; exact I.zero_mem)
    (fun {a b} ha hb => by
      change C d (a + b) ∈ I
      rw [map_add]; exact I.add_mem ha hb)
    (fun {a} ha => by
      change C d (-a) ∈ I
      rw [map_neg]; exact I.neg_mem ha)
    (fun {c a} ha => by
      change C d (c * a) ∈ I
      rw [map_mul]; exact I.mul_mem_left _ _ ha)
    (fun {c a} ha => by
      change C d (c * a) ∈ I
      rw [map_mul]; exact I.mul_mem_right _ _ ha)
  have hmemJ : ∀ a, a ∈ J ↔ C d a ∈ I := fun a => TwoSidedIdeal.mem_mk' _ _ _ _ _ _ a
  have hJ0 : J ≠ ⊥ := by
    intro hJ
    have hmem : coeff d f 0 ∈ J := by
      rw [hmemJ, ← hfC]; exact hfI
    rw [hJ, TwoSidedIdeal.mem_bot] at hmem
    exact hf0 (by rw [hfC, hmem, map_zero])
  have hJd : ∀ a ∈ J, d a ∈ J := fun a ha => by
    rw [hmemJ] at ha ⊢
    have : C d (d a) = X d * C d a - C d a * X d := by rw [X_mul_C]; abel
    rw [this]
    exact I.sub_mem (I.mul_mem_left _ _ ha) (I.mul_mem_right _ _ ha)
  have h1 : (1 : k) ∈ J := by rw [hstable J hJ0 hJd]; trivial
  rw [hmemJ, map_one] at h1
  exact h1

end DiffPoly

namespace WeylDiv

open _root_.Polynomial

/-! ### `k[X]` is left Noetherian when `k` is -/

section Poly

variable (k : Type u) [Ring k]

/-- The zero derivation. -/
def zeroDer : RingDerivation k where
  toFun _ := 0
  map_add' _ _ := (add_zero 0).symm
  leibniz' _ _ := by rw [zero_mul, mul_zero, add_zero]

theorem X_mul_C_zeroDer (a : k) : (X : k[X]) * C a = C a * X + C (zeroDer k a) := by
  rw [show zeroDer k a = 0 from rfl, map_zero, add_zero]
  exact (commute_X (C a)).eq

/-- `k[x; 0] → k[X]`, `x ↦ X`. -/
noncomputable def ofZeroDer : DiffPoly (zeroDer k) →+* k[X] :=
  DiffPoly.lift C X (X_mul_C_zeroDer k)

theorem ofZeroDer_surjective : Function.Surjective (ofZeroDer k) := by
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    exact ⟨a + b, map_add _ _ _⟩
  | monomial n a =>
    refine ⟨DiffPoly.C _ a * DiffPoly.X _ ^ n, ?_⟩
    rw [map_mul, map_pow, ofZeroDer, DiffPoly.lift_C, DiffPoly.lift_X, C_mul_X_pow_eq_monomial]

/-- **`k[X]` is left Noetherian when `k` is** (`k` noncommutative; Mathlib's Hilbert basis theorem
is only for commutative rings). -/
theorem isNoetherianRing_polynomial [IsNoetherianRing k] : IsNoetherianRing k[X] :=
  have : IsNoetherianRing (DiffPoly (zeroDer k)) := DiffPoly.isNoetherianRing
  isNoetherianRing_of_surjective _ _ (ofZeroDer k) (ofZeroDer_surjective k)

end Poly

/-! ### The Weyl algebra over a division ring -/

variable (D : Type u) [DivisionRing D]

/-- `d/dy` on `D[y]`. -/
noncomputable def dy : RingDerivation D[X] where
  toFun p := derivative p
  map_add' _ _ := derivative_add
  leibniz' _ _ := derivative_mul

theorem dy_apply (p : D[X]) : dy D p = derivative p := rfl

/-- The first Weyl algebra `A₁(D) = D[y][z; d/dy]` (so `z y = y z + 1`). -/
abbrev A1 : Type u := DiffPoly (dy D)

/-- The nonzero `d/dy`-stable two-sided ideals of `D[y]` are `⊤` (characteristic `0`). -/
theorem dy_stable [CharZero D] (J : TwoSidedIdeal D[X]) (hJ : J ≠ ⊥)
    (hd : ∀ a ∈ J, dy D a ∈ J) : J = ⊤ := by
  classical
  obtain ⟨x, hxJ, hx0⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hJ)
  have hx0' : x ≠ 0 := fun hc => hx0 (hc ▸ TwoSidedIdeal.zero_mem _)
  have hex : ∃ n, ∃ g ∈ J, g ≠ 0 ∧ g.natDegree = n := ⟨_, x, hxJ, hx0', rfl⟩
  obtain ⟨g, hgJ, hg0, hgn⟩ := Nat.find_spec hex
  rcases eq_or_ne (Nat.find hex) 0 with h0 | hpos
  · rw [h0] at hgn
    have hgC : g = C (g.coeff 0) := eq_C_of_natDegree_eq_zero hgn
    have hc : g.coeff 0 ≠ 0 := fun hc => hg0 (by rw [hgC, hc, map_zero])
    rw [← J.one_mem_iff]
    have h1 : C (g.coeff 0)⁻¹ * g = 1 := by
      rw [hgC, coeff_C_zero, ← map_mul, inv_mul_cancel₀ hc, map_one]
    rw [← h1]
    exact J.mul_mem_left _ _ hgJ
  · exfalso
    have hdeg : g.natDegree ≠ 0 := hgn ▸ hpos
    have hlt := natDegree_derivative_lt hdeg
    obtain ⟨m, hm⟩ : ∃ m, g.natDegree = m + 1 := ⟨g.natDegree - 1, by omega⟩
    have hd0 : derivative g ≠ 0 := by
      intro h
      have := coeff_derivative g m
      rw [h, coeff_zero, ← hm] at this
      exact mul_ne_zero (leadingCoeff_ne_zero.mpr hg0) (Nat.cast_add_one_ne_zero m) this.symm
    have hmin := Nat.find_min' hex ⟨derivative g, hd g hgJ, hd0, rfl⟩
    omega

/-- **`A₁(D)` is simple** for a division ring `D` of characteristic `0`. -/
theorem isSimpleRing [CharZero D] : IsSimpleRing (A1 D) :=
  DiffPoly.isSimpleRing_of_central (dy D) X (fun a => (commute_X a).symm.eq)
    (by rw [dy_apply, derivative_X]; exact one_ne_zero) (dy_stable D)

/-- `A₁(D)` is a domain. -/
theorem isDomain : IsDomain (A1 D) := DiffPoly.isDomain

/-- `A₁(D)` is left Noetherian. -/
theorem isNoetherianRing : IsNoetherianRing (A1 D) :=
  have : IsNoetherianRing D[X] := isNoetherianRing_polynomial D
  DiffPoly.isNoetherianRing

/-- **`A₁(D)` is left Ore**: a left Noetherian domain (Goldie). -/
@[instance_reducible] noncomputable def oreSet : OreLocalization.OreSet (nonZeroDivisors (A1 D)) :=
  have : IsNoetherianRing (A1 D) := isNoetherianRing D
  have : IsDomain (A1 D) := isDomain D
  GoldieQuotient.oreSet fun a h => by simpa using h 1

/-- The constants `D → A₁(D)`. -/
noncomputable def ι : D →+* A1 D := (DiffPoly.C (dy D)).comp C

theorem ι_injective : Function.Injective (ι D) :=
  (DiffPoly.C_injective _).comp C_injective

theorem charZero [CharZero D] : CharZero (A1 D) := charZero_of_injective_ringHom (ι_injective D)

/-- The polynomial variable `y ∈ A₁(D)`. -/
noncomputable def y : A1 D := DiffPoly.C (dy D) X

theorem y_ne_zero : y D ≠ 0 := fun h =>
  X_ne_zero (DiffPoly.C_injective (dy D) (h.trans (map_zero _).symm))

theorem ι_mul_y (c : D) : ι D c * y D = y D * ι D c := by
  change DiffPoly.C _ (C c) * DiffPoly.C _ X = DiffPoly.C _ X * DiffPoly.C _ (C c)
  rw [← map_mul, ← map_mul, (commute_X (C c)).eq]

/-- No nonzero constant lies in the left ideal `A₁(D) y`: compare top `z`-coefficients. -/
theorem eq_zero_of_ι_eq_mul_y (c : D) (b : A1 D) (h : ι D c = b * y D) : c = 0 := by
  change DiffPoly.C _ (C c) = b * DiffPoly.C _ X at h
  rcases eq_or_ne b 0 with rfl | hb
  · rw [zero_mul] at h
    exact C_eq_zero.mp (DiffPoly.C_injective _ (by rw [h, map_zero]))
  obtain ⟨n, hn, hn0⟩ := DiffPoly.exists_degLe_coeff_ne_zero hb
  have key := DiffPoly.coeff_mul_top hn (DiffPoly.degLe_C (d := dy D) X)
  rw [Nat.add_zero, ← h, DiffPoly.coeff_C, DiffPoly.coeff_C, ite_eq_left rfl] at key
  rcases eq_or_ne n 0 with rfl | hn'
  · rw [ite_eq_left rfl] at key
    have := congrArg (fun p : D[X] => p.coeff 0) key
    simpa [coeff_mul_X_zero] using this
  · rw [ite_eq_right (Ne.symm hn')] at key
    exact absurd key.symm (mul_ne_zero hn0 X_ne_zero)

end WeylDiv

namespace R_101715

/-- **The Weyl tower step**: `B D = A₁(D) = D[y][z; d/dy]`, `ι` the constants, `y` the variable. -/
noncomputable def weylStep : StepData where
  B D := WeylDiv.A1 D
  ι D := WeylDiv.ι D
  y D := WeylDiv.y D
  isSimpleRing D := WeylDiv.isSimpleRing D
  isDomain D := WeylDiv.isDomain D
  oreSet D := WeylDiv.oreSet D
  charZero D := WeylDiv.charZero D
  y_ne_zero D := WeylDiv.y_ne_zero D
  y_comm D c := WeylDiv.ι_mul_y D c
  eq_zero_of_ι_eq_mul_y D c b h := WeylDiv.eq_zero_of_ι_eq_mul_y D c b h

end R_101715

end DartLean
