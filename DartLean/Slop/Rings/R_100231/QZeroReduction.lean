module

public import DartLean.Slop.CommutativeAlgebra.MoriCC1
public import DartLean.Slop.Rings.R_100231.RoitmanWeights

@[expose] public section

/-! # `CC¹` for `(B/I)[z]/(z²)` from its degree-one part

Let `I` be an ideal of a polynomial ring `B` over a field with `B_{≥3} ⊆ I`.  An element of
`Q = (B/I)[z]/(z²)` is represented by a pair `(a, b)` (for `a + b z`), and `y x = 0` in `Q` is
`QZero I y x : f a ∈ I ∧ f b + g a ∈ I` for `y = (f, g)`, `x = (a, b)`.

`cc1_QZero_of_linear` reduces `CC¹` for `Q` to sequences of *linear forms*, following the
opening of the proof of Lemma 3.5 in M. Roitman, *On Mori domains and commutative rings with CC¹
II*, J. Pure Appl. Algebra **61** (1989) 53–77:

1. a pair `(f, g)` with `f(0) ≠ 0` is a unit of `Q` (`f` is invertible modulo `B_{≥3}`), so all
   terms of a violating sequence have `a(0) = f(0) = 0`;
2. the `z`-constant terms `b(0)`, `g(0)` are removed by subtracting multiples of a fixed term
   ("`dim Q₊ / R₊Q = 1`");
3. once every component lies in `B_{≥1}`, only the linear parts matter, since
   `B_{≥1} · B_{≥2} ⊆ B_{≥3} ⊆ I`.
-/

namespace DartLean

namespace R_100231

open MvPolynomial R_100231 MoriCC1

variable {σ K : Type*} [Field K]

/-- `y x = 0` in `(B/I)[z]/(z²)`, for `y = f + g z`, `x = a + b z`. -/
def QZero (I : Ideal (MvPolynomial σ K)) (y x : MvPolynomial σ K × MvPolynomial σ K) : Prop :=
  y.1 * x.1 ∈ I ∧ y.1 * x.2 + y.2 * x.1 ∈ I

variable {I : Ideal (MvPolynomial σ K)}

theorem QZero_comm {y x : MvPolynomial σ K × MvPolynomial σ K} : QZero I y x ↔ QZero I x y := by
  unfold QZero; rw [mul_comm y.1 x.1, mul_comm y.1 x.2, mul_comm y.2 x.1, add_comm]

/-- `x - r x'` for pairs. -/
noncomputable def lc (x x' : MvPolynomial σ K × MvPolynomial σ K) (r : MvPolynomial σ K) :
    MvPolynomial σ K × MvPolynomial σ K :=
  (x.1 - r * x'.1, x.2 - r * x'.2)

theorem QZero_lc {y x x' : MvPolynomial σ K × MvPolynomial σ K} (r : MvPolynomial σ K)
    (hx' : QZero I y x') : QZero I y (lc x x' r) ↔ QZero I y x := by
  unfold QZero lc
  simp only
  have e1 : y.1 * (x.1 - r * x'.1) = y.1 * x.1 - r * (y.1 * x'.1) := by ring
  have e2 : y.1 * (x.2 - r * x'.2) + y.2 * (x.1 - r * x'.1) =
      (y.1 * x.2 + y.2 * x.1) - r * (y.1 * x'.2 + y.2 * x'.1) := by ring
  rw [e1, e2]
  have h1 := I.mul_mem_left r hx'.1
  have h2 := I.mul_mem_left r hx'.2
  constructor
  · rintro ⟨a, b⟩
    exact ⟨by simpa using I.add_mem a h1, by simpa using I.add_mem b h2⟩
  · rintro ⟨a, b⟩
    exact ⟨I.sub_mem a h1, I.sub_mem b h2⟩

theorem QZero_lc_left {y y' x : MvPolynomial σ K × MvPolynomial σ K} (r : MvPolynomial σ K)
    (hy' : QZero I y' x) : QZero I (lc y y' r) x ↔ QZero I y x := by
  rw [QZero_comm, QZero_lc r (QZero_comm.mp hy'), QZero_comm]

theorem mem_Bge_one_iff {f : MvPolynomial σ K} : f ∈ Bge 1 ↔ f.coeff 0 = 0 := by
  constructor
  · intro h; by_contra hne; have := mem_Bge.mp h 0 hne; simp at this
  · intro h
    refine mem_Bge.mpr fun μ hμ => ?_
    by_contra hlt
    have : μ.degree = 0 := by omega
    rw [Finsupp.degree_eq_zero_iff] at this
    subst this; exact hμ h

variable (h3 : ∀ f ∈ Bge (σ := σ) (K := K) 3, f ∈ I)
include h3

/-- A polynomial with nonzero constant term is a unit modulo `I` (as `B_{≥3} ⊆ I`). -/
theorem mem_of_const_ne_zero {f a : MvPolynomial σ K} (hf : f.coeff 0 ≠ 0) (ha : f * a ∈ I) :
    a ∈ I := by
  set c := f.coeff 0
  set e := C c⁻¹ * f - 1 with he
  have he1 : e ∈ Bge 1 := by
    rw [mem_Bge_one_iff, he]
    simp [MvPolynomial.coeff_C_mul, c, hf]
  have hid : (1 - e + e ^ 2) * C c⁻¹ * (f * a) = a + e ^ 3 * a := by
    have : C c⁻¹ * f = 1 + e := by rw [he]; ring
    calc (1 - e + e ^ 2) * C c⁻¹ * (f * a) = (1 - e + e ^ 2) * (C c⁻¹ * f) * a := by ring
      _ = a + e ^ 3 * a := by rw [this]; ring
  have he3 : e ^ 3 * a ∈ I := by
    refine h3 _ ?_
    have h2 := mul_mem_Bge he1 he1
    have h3' := mul_mem_Bge (mul_mem_Bge h2 he1) (mem_Bge_of_nonpos (le_refl 0) a)
    simpa [pow_succ, pow_two] using h3'
  have := I.mul_mem_left ((1 - e + e ^ 2) * C c⁻¹) ha
  rw [hid] at this
  simpa using I.sub_mem this he3

theorem components_mem_of_QZero {f g a b : MvPolynomial σ K} (hf : f.coeff 0 ≠ 0)
    (h : QZero I (f, g) (a, b)) : a ∈ I ∧ b ∈ I := by
  have ha := mem_of_const_ne_zero h3 hf h.1
  refine ⟨ha, mem_of_const_ne_zero h3 hf ?_⟩
  have := I.sub_mem h.2 (I.mul_mem_left g ha)
  simpa using this

omit h3 in
theorem QZero_of_mem {y : MvPolynomial σ K × MvPolynomial σ K} {a b : MvPolynomial σ K}
    (ha : a ∈ I) (hb : b ∈ I) : QZero I y (a, b) :=
  ⟨I.mul_mem_left _ ha, I.add_mem (I.mul_mem_left _ hb) (I.mul_mem_left _ ha)⟩

/-- Step 1: constant terms of the `z⁰`-components vanish. -/
theorem step1 {x y : ℕ → MvPolynomial σ K × MvPolynomial σ K} (hv : CC1Viol (QZero I) x y) :
    ∃ x' y' : ℕ → MvPolynomial σ K × MvPolynomial σ K, CC1Viol (QZero I) x' y' ∧
      ∀ n, (x' n).1.coeff 0 = 0 ∧ (y' n).1.coeff 0 = 0 := by
  refine ⟨fun n => x (n + 1), fun n => y (n + 1), hv.shift 1, fun n => ⟨?_, ?_⟩⟩
  · by_contra hne
    have h := QZero_comm.mp (hv.1 (n + 2) (n + 1) (by omega))
    obtain ⟨h1, h2⟩ := components_mem_of_QZero h3 hne h
    exact hv.2 (n + 2) (QZero_comm.mpr (QZero_of_mem h1 h2))
  · by_contra hne
    have h := hv.1 (n + 1) 0 (by omega)
    obtain ⟨h1, h2⟩ := components_mem_of_QZero h3 hne h
    exact hv.2 0 (QZero_of_mem h1 h2)

omit h3 in
/-- Step 2 for `x`: the constant terms of the `z¹`-components of `x` vanish. -/
theorem step2x {x y : ℕ → MvPolynomial σ K × MvPolynomial σ K} (hv : CC1Viol (QZero I) x y)
    (h1 : ∀ n, (x n).1.coeff 0 = 0 ∧ (y n).1.coeff 0 = 0) :
    ∃ x' y' : ℕ → MvPolynomial σ K × MvPolynomial σ K, CC1Viol (QZero I) x' y' ∧
      ∀ n, (x' n).1.coeff 0 = 0 ∧ (y' n).1.coeff 0 = 0 ∧ (x' n).2.coeff 0 = 0 := by
  by_cases hex : ∃ i, (x i).2.coeff 0 ≠ 0
  · obtain ⟨i, hi⟩ := hex
    let r : ℕ → MvPolynomial σ K := fun n => C ((x (n + i + 1)).2.coeff 0 / (x i).2.coeff 0)
    refine ⟨fun n => lc (x (n + i + 1)) (x i) (r n), fun n => y (n + i + 1), ⟨fun n k hk => ?_,
      fun n hn => ?_⟩, fun n => ⟨?_, (h1 _).2, ?_⟩⟩
    · exact (QZero_lc (r k) (hv.1 _ _ (by omega))).mpr (hv.1 _ _ (by omega))
    · exact hv.2 _ ((QZero_lc (r n) (hv.1 _ _ (by omega))).mp hn)
    · simp [lc, r, MvPolynomial.coeff_C_mul, (h1 _).1]
    · simp only [lc, r, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, MvPolynomial.coeff_C_mul]
      rw [div_mul_cancel₀ _ hi, sub_self]
  · push Not at hex
    exact ⟨x, y, hv, fun n => ⟨(h1 n).1, (h1 n).2, hex n⟩⟩

omit h3 in
/-- Step 2 for `y`. -/
theorem step2y {x y : ℕ → MvPolynomial σ K × MvPolynomial σ K} (hv : CC1Viol (QZero I) x y)
    (h1 : ∀ n, (x n).1.coeff 0 = 0 ∧ (y n).1.coeff 0 = 0 ∧ (x n).2.coeff 0 = 0) :
    ∃ x' y' : ℕ → MvPolynomial σ K × MvPolynomial σ K, CC1Viol (QZero I) x' y' ∧
      ∀ n, (x' n).1.coeff 0 = 0 ∧ (y' n).1.coeff 0 = 0 ∧ (x' n).2.coeff 0 = 0 ∧
        (y' n).2.coeff 0 = 0 := by
  by_cases hfr : ∀ N, ∃ n ≥ N, (y n).2.coeff 0 ≠ 0
  · have hm : ∀ n, ∃ m, n < m ∧ (y m).2.coeff 0 ≠ 0 := fun n => by
      obtain ⟨m, hm, hne⟩ := hfr (n + 1); exact ⟨m, by omega, hne⟩
    choose m hm hne using hm
    let r : ℕ → MvPolynomial σ K := fun n => C ((y n).2.coeff 0 / (y (m n)).2.coeff 0)
    refine ⟨x, fun n => lc (y n) (y (m n)) (r n), ⟨fun n k hk => ?_, fun n hn => ?_⟩,
      fun n => ⟨(h1 n).1, ?_, (h1 n).2.2, ?_⟩⟩
    · exact (QZero_lc_left (r n) (hv.1 _ _ (by have := hm n; omega))).mpr (hv.1 _ _ hk)
    · exact hv.2 _ ((QZero_lc_left (r n) (hv.1 _ _ (hm n))).mp hn)
    · simp [lc, r, MvPolynomial.coeff_C_mul, (h1 _).2.1]
    · simp only [lc, r, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, MvPolynomial.coeff_C_mul]
      rw [div_mul_cancel₀ _ (hne n), sub_self]
  · push Not at hfr
    obtain ⟨N, hN⟩ := hfr
    refine ⟨fun n => x (n + N), fun n => y (n + N), hv.shift N, fun n =>
      ⟨(h1 _).1, (h1 _).2.1, (h1 _).2.2, hN _ (by omega)⟩⟩

omit h3 in
theorem sub_hcZ_one_mem {f : MvPolynomial σ K} (hf : f ∈ Bge 1) : f - hcZ 1 f ∈ Bge 2 := by
  refine mem_Bge.mpr fun μ hμ => ?_
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_hcZ] at hμ
  split_ifs at hμ with h
  · simp at hμ
  · have := mem_Bge.mp hf μ (by simpa using hμ); omega

/-- Step 3: for components in `B_{≥1}`, `QZero` only depends on the linear parts. -/
theorem QZero_iff_linear {y x : MvPolynomial σ K × MvPolynomial σ K}
    (hy1 : y.1 ∈ Bge 1) (hy2 : y.2 ∈ Bge 1) (hx1 : x.1 ∈ Bge 1) (hx2 : x.2 ∈ Bge 1) :
    QZero I y x ↔ QZero I (hcZ 1 y.1, hcZ 1 y.2) (hcZ 1 x.1, hcZ 1 x.2) := by
  have key : ∀ f a : MvPolynomial σ K, f ∈ Bge 1 → a ∈ Bge 1 → f * a - hcZ 1 f * hcZ 1 a ∈ I := by
    intro f a hf ha
    refine h3 _ ?_
    have e : f * a - hcZ 1 f * hcZ 1 a = (f - hcZ 1 f) * a + hcZ 1 f * (a - hcZ 1 a) := by ring
    rw [e]
    refine add_mem ?_ ?_
    · simpa using mul_mem_Bge (sub_hcZ_one_mem hf) ha
    · simpa [add_comm] using mul_mem_Bge (Hd_le_Bge (hcZ_mem_Hd 1 f)) (sub_hcZ_one_mem ha)
  have k1 := key _ _ hy1 hx1
  have k2 : (y.1 * x.2 + y.2 * x.1) - (hcZ 1 y.1 * hcZ 1 x.2 + hcZ 1 y.2 * hcZ 1 x.1) ∈ I := by
    have := I.add_mem (key _ _ hy1 hx2) (key _ _ hy2 hx1)
    convert this using 1; ring
  unfold QZero
  simp only
  constructor
  · rintro ⟨a, b⟩; exact ⟨by simpa using I.sub_mem a k1, by simpa using I.sub_mem b k2⟩
  · rintro ⟨a, b⟩; exact ⟨by simpa using I.add_mem a k1, by simpa using I.add_mem b k2⟩

/-- **`CC¹` for `(B/I)[z]/(z²)` from its linear part.** -/
theorem cc1_QZero_of_linear
    (hlin : ∀ x y : ℕ → MvPolynomial σ K × MvPolynomial σ K,
      (∀ n, (x n).1 ∈ Hd 1 ∧ (x n).2 ∈ Hd 1 ∧ (y n).1 ∈ Hd 1 ∧ (y n).2 ∈ Hd 1) →
      ¬ CC1Viol (QZero I) x y) :
    CC1 (QZero I) := by
  intro x y hv
  obtain ⟨x1, y1, hv1, hc1⟩ := step1 h3 hv
  obtain ⟨x2, y2, hv2, hc2⟩ := step2x hv1 hc1
  obtain ⟨x3, y3, hv3, hc3⟩ := step2y hv2 hc2
  have hB : ∀ n, (x3 n).1 ∈ Bge 1 ∧ (x3 n).2 ∈ Bge 1 ∧ (y3 n).1 ∈ Bge 1 ∧ (y3 n).2 ∈ Bge 1 :=
    fun n => ⟨mem_Bge_one_iff.mpr (hc3 n).1, mem_Bge_one_iff.mpr (hc3 n).2.2.1,
      mem_Bge_one_iff.mpr (hc3 n).2.1, mem_Bge_one_iff.mpr (hc3 n).2.2.2⟩
  let L : MvPolynomial σ K × MvPolynomial σ K → MvPolynomial σ K × MvPolynomial σ K :=
    fun p => (hcZ 1 p.1, hcZ 1 p.2)
  refine hlin (fun n => L (x3 n)) (fun n => L (y3 n)) (fun n => ⟨hcZ_mem_Hd _ _,
    hcZ_mem_Hd _ _, hcZ_mem_Hd _ _, hcZ_mem_Hd _ _⟩) ⟨fun n i hi => ?_, fun n hn => ?_⟩
  · exact (QZero_iff_linear h3 (hB n).2.2.1 (hB n).2.2.2 (hB i).1 (hB i).2.1).mp (hv3.1 n i hi)
  · exact hv3.2 n ((QZero_iff_linear h3 (hB n).2.2.1 (hB n).2.2.2 (hB n).1 (hB n).2.1).mpr hn)

end R_100231

end DartLean
