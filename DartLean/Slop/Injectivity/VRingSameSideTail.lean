module

public import DartLean.Slop.Regular.CleanContinuous
public import DartLean.Slop.Injectivity.OrthogonalShift
public import Mathlib.Data.Nat.Pairing

@[expose] public section

/-! # Tail projections for the same-sided V-ring obstruction

The matrix units of a split shift act on its successive defects. In a regular
left self-injective ring, partial maps of the coordinate set can be interpolated
on these defects and extended by zero on a cyclic complement. The strict tails
then embed in pairwise orthogonal blocks by reindexing with the natural pairing
function.
-/

namespace DartLean.VRingSameSideTail

variable {B : Type*} [Ring B]

/-- The projections and split maps needed for the same-sided tail obstruction. -/
structure TailSystem (B : Type*) [Ring B] where
  g : ℕ → B
  p : ℕ → B
  x : ℕ → B
  y : ℕ → B
  hg : ∀ i, IsIdempotentElem (g i)
  hgne : ∀ i, g i ≠ 0
  hnest : ∀ i j, i ≤ j → g i * g j = g j ∧ g j * g i = g j
  hp : ∀ i, IsIdempotentElem (p i)
  horth : ∀ i j, i ≠ j → p i * p j = 0
  hgx : ∀ i, g i * x i = x i
  hxp : ∀ i, x i * p i = x i
  hpy : ∀ i, p i * y i = y i
  hyg : ∀ i, y i * g i = y i
  hxy : ∀ i, x i * y i = g i
  hzero : ∀ b : B, (∀ i, g i * b = b) → b = 0

/-- A proper split shift produces nonzero decreasing tails with zero common fixed part. -/
theorem exists_tailSystem (hreg : IsVonNeumannRegular B) (hI : Module.Injective B B)
    {u v : B} (huv : u * v = 1) (hvu : v * u ≠ 1) : Nonempty (TailSystem B) := by
  classical
  let e := 1 - v * u
  have he : IsIdempotentElem e := by
    change (1 - v * u) * (1 - v * u) = 1 - v * u
    rw [sub_mul, one_mul, mul_sub, mul_one, mul_assoc v u (v * u),
      ← mul_assoc u v u, huv, one_mul, sub_self, sub_zero]
  have he₀ : e ≠ 0 := sub_ne_zero.mpr hvu.symm
  have hue : u * e = 0 := by
    change u * (1 - v * u) = 0
    rw [mul_sub, mul_one, ← mul_assoc, huv, one_mul, sub_self]
  have hev : e * v = 0 := by
    change (1 - v * u) * v = 0
    rw [sub_mul, one_mul, mul_assoc, huv, mul_one, sub_self]
  let X (i : ℕ) := v ^ i * e
  let Y (i : ℕ) := e * u ^ i
  have hYX (i j : ℕ) : Y i * X j = if i = j then e else 0 :=
    shift_products huv he hue hev i j
  have hXe (i : ℕ) : X i * e = X i := by simp only [X, mul_assoc, he.eq]
  have heY (i : ℕ) : e * Y i = Y i := by simp only [Y, ← mul_assoc, he.eq]
  let m (i j : ℕ) := X i * Y j
  have hm (i j k l : ℕ) (hjk : j = k) : m i j * m k l = m i l := by
    subst k
    change (X i * Y j) * (X j * Y l) = _
    rw [← mul_assoc, mul_assoc (X i), hYX, ite_eq_left rfl, hXe]
  have hm₀ (i j k l : ℕ) (hjk : j ≠ k) : m i j * m k l = 0 := by
    change (X i * Y j) * (X k * Y l) = _
    rw [← mul_assoc, mul_assoc (X i), hYX, ite_eq_right hjk, mul_zero, zero_mul]
  let E (i : ℕ) := m i i
  have hEne (i : ℕ) : E i ≠ 0 := by
    intro hi
    have hYE : Y i * E i = Y i := by
      change Y i * (X i * Y i) = Y i
      rw [← mul_assoc, hYX, ite_eq_left rfl, heY]
    have hh : Y i * E i * X i = e := by rw [hYE, hYX, ite_eq_left rfl]
    exact he₀ (by rwa [hi, mul_zero, zero_mul, eq_comm] at hh)
  let H : Ideal B := Ideal.span (Set.range E)
  obtain ⟨d, hd, heH⟩ := exists_idem_isEssentialIn (isCSRing_of_injective hI) H
  let D := 1 - d
  let K : Ideal B := Ideal.span {D}
  have hHK : IsEssential (H ⊔ K) := by
    have hc := IsIdempotentElem.isCompl_span_singleton_one_sub hd
    exact isEssentialIn_top_iff.mp
      (hc.sup_eq_top ▸ heH.sup_disjoint (isEssentialIn_self K) hc.disjoint)
  have hEd (i : ℕ) : E i * d = E i :=
    (TauCeti.mem_span_singleton_iff_mul_eq_self hd).mp (heH.le (Ideal.subset_span ⟨i, rfl⟩))
  have hDd : D * d = 0 := by
    change (1 - d) * d = 0
    rw [sub_mul, one_mul, hd.eq, sub_self]
  have hns := CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hreg
  have hdetect (a : B) (ha : ∀ i, E i * a = 0) (hDa : D * a = 0) : a = 0 := by
    refine hns a (hHK.mono (sup_le ?_ ?_))
    · rw [show H = Ideal.span (Set.range E) from rfl, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact mem_leftAnnihilator_singleton.mpr (ha i)
    · rw [show K = Ideal.span {D} from rfl, Ideal.span_le, Set.singleton_subset_iff]
      exact mem_leftAnnihilator_singleton.mpr hDa
  let row (s : ℕ → Option ℕ) (i : ℕ) : B := (s i).elim 0 (m i)
  have himpl (s : ℕ → Option ℕ) :
      ∃ a : B, (∀ i, E i * a = row s i) ∧ D * a = 0 := by
    obtain ⟨a, ha⟩ := exists_mul_eq_of_orthogonal (Module.Baer.of_injective hI)
      (fun i j hij => hm₀ i i j j hij) (c := row s) (fun i => by
        cases h : s i with
        | none => simp [row, h]
        | some j => simpa only [row, h, Option.elim_some] using hm i i i j rfl)
    exact ⟨d * a, fun i => by rw [← mul_assoc, hEd, ha], by rw [← mul_assoc, hDd, zero_mul]⟩
  choose F hF hFD using himpl
  have hFzero : F (fun _ => none) = 0 := hdetect _ (fun i => hF _ i) (hFD _)
  have hFmul (s t : ℕ → Option ℕ) :
      F s * F t = F (fun i => (s i).bind t) := by
    apply sub_eq_zero.mp
    refine hdetect _ (fun i => ?_) ?_
    · rw [mul_sub, ← mul_assoc, hF, hF]
      cases hs : s i with
      | none => simp [row, hs]
      | some j =>
        rw [show row s i = m i j from by simp [row, hs]]
        have hmid : m i j * E j = m i j := hm i j j j rfl
        rw [← hmid, mul_assoc, hF]
        change m i j * row t j - row (fun i => (s i).bind t) i = 0
        cases ht : t j with
        | none => simp [row, hs, ht]
        | some k =>
          simp only [row, hs, ht, Option.bind_some, Option.elim_some]
          rw [hm i j j k rfl, sub_self]
    · rw [mul_sub, ← mul_assoc, hFD, hFD, zero_mul, sub_self]
  let tail (i n : ℕ) : Option ℕ := if i < n then some n else none
  let block (i n : ℕ) : Option ℕ := if (Nat.unpair n).1 = i then some n else none
  let into (i n : ℕ) : Option ℕ := if i < n then some (Nat.pair i n) else none
  let out (i n : ℕ) : Option ℕ :=
    if (Nat.unpair n).1 = i ∧ i < (Nat.unpair n).2 then some (Nat.unpair n).2 else none
  refine ⟨⟨fun i => F (tail i), fun i => F (block i), fun i => F (into i),
    fun i => F (out i), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    change F (tail i) * F (tail i) = F (tail i)
    rw [hFmul]
    congr 1
    funext n
    by_cases h : i < n <;> simp [tail, h]
  · intro i hi
    have ht := hF (tail i) (i + 1)
    rw [hi, mul_zero] at ht
    exact hEne (i + 1) (by simpa [row, tail, E] using ht.symm)
  · intro i j hij
    rw [hFmul, hFmul]
    constructor <;> congr 1 <;> funext n <;> by_cases h : j < n <;> by_cases hi : i < n
    all_goals first | omega | simp [tail, h, hi]
  · intro i
    change F (block i) * F (block i) = F (block i)
    rw [hFmul]
    congr 1
    funext n
    by_cases h : (Nat.unpair n).1 = i <;> simp [block, h]
  · intro i j hij
    rw [hFmul, ← hFzero]
    congr 1
    funext n
    by_cases h : (Nat.unpair n).1 = i
    · simp [block, h, hij]
    · simp [block, h]
  · intro i
    rw [hFmul]
    congr 1
    funext n
    by_cases h : i < n <;> simp [tail, into, h]
  · intro i
    rw [hFmul]
    congr 1
    funext n
    by_cases h : i < n <;> simp [into, block, h, Nat.unpair_pair]
  · intro i
    rw [hFmul]
    congr 1
    funext n
    by_cases h : (Nat.unpair n).1 = i <;> simp [block, out, h]
  · intro i
    rw [hFmul]
    congr 1
    funext n
    by_cases h : (Nat.unpair n).1 = i ∧ i < (Nat.unpair n).2
    · simp [out, tail, h]
    · simp [out, h]
  · intro i
    rw [hFmul]
    congr 1
    funext n
    by_cases h : i < n <;> simp [into, out, tail, h, Nat.unpair_pair]
  · intro b hb
    refine hdetect b (fun n => ?_) ?_
    · rw [← hb n, ← mul_assoc, hF]
      simp [row, tail]
    · rw [← hb 0, ← mul_assoc, hFD, zero_mul]

end DartLean.VRingSameSideTail
