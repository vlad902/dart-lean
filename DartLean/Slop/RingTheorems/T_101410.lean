module

public import DartLean.Slop.RingTheorems.T_101428
public import DartLean.Slop.RingTheorems.T_100756
public import DartLean.Slop.RingTheorems.T_615

@[expose] public section

/-! # Semiprime left serial rings are left Ore

The singular quotient of a left serial ring is left nonsingular and left serial, hence left
semihereditary. The Ore condition there descends through the singular ideal once regular elements
are shown to lift. Elimination using comparability of the left ideals in each column reduces
that lifting step to the diagonal corners. Semiprimeness makes a nonsingular corner entry
cancellable on its entire right row. Tuganbaev, *Semidistributive Modules and Rings*, gives the
two-sided serial Ore theorem in 11.70(2) and the semiprime one-sided structure theorem in 11.74(1).
The one-sided Ore implication is proved here directly, without using the prime factor decomposition.
-/

namespace DartLean
namespace SerialSemiprimeOre

open SerialOre SerialOreReversal NoethSerial MulOpposite

universe u

variable {R : Type u} [Ring R] {ι : Type*} [Fintype ι] {e : ι → R}

local notation "Z" => singularIdeal R
private abbrev singularQuotientMap (R : Type u) [Ring R] :=
  Ideal.Quotient.mk (singularIdeal R).asIdeal

local notation "π" => singularQuotientMap R

private theorem pi_eq_zero {a : R} : π a = 0 ↔ a ∈ Z :=
  Ideal.Quotient.eq_zero_iff_mem.trans TwoSidedIdeal.mem_asIdeal

private theorem good_corner (h11 : P_11 R) {f c : R} (hf : IsIdempotentElem f)
    (hcu : CU f) (hcR : c * f = c) (hcZ : c ∉ Z) :
    ∀ b, f * b = b → c * b = 0 → b = 0 := by
  intro b hb hcb
  have hc0 : c ≠ 0 := fun h => hcZ (h ▸ (singularIdeal R).zero_mem)
  apply h11 b
  intro r
  let z := b * r * f
  have hzR : z * f = z := by simp only [z, mul_assoc, hf.eq]
  have hzL : f * z = z := by simp only [z, ← mul_assoc, hb]
  have hcz : c * z = 0 := by simp only [z, ← mul_assoc, hcb, zero_mul]
  have hzZ := mem_singularIdeal_of_column_kernel hf hcu hzL hcR hc0 hcz
  rcases hcu z c hzR hcR with ⟨d, hd⟩ | ⟨d, hd⟩
  · calc
      b * r * b = z * b := by rw [show z * b = b * r * (f * b) by simp only [z, mul_assoc], hb]
      _ = 0 := by rw [hd, mul_assoc, hcb, mul_zero]
  · exact (hcZ (hd.symm ▸ (singularIdeal R).mul_mem_left d z hzZ)).elim

private theorem exists_nonzero_family (h77 : P_77.left R) :
    ∃ (κ : Type u) (_ : Fintype κ) (f : κ → R), CompleteOrthogonalIdempotents f ∧
      (∀ i, f i ≠ 0) ∧ ∀ i, CU (f i) := by
  classical
  obtain ⟨κ, _, f, hf, hcu⟩ := exists_family_left h77
  refine ⟨{i // f i ≠ 0}, inferInstance, fun i => f i, ⟨⟨fun i => hf.idem i, ?_⟩, ?_⟩,
    fun i => i.property, fun i => hcu i⟩
  · intro i j hij
    exact hf.ortho (fun h => hij (Subtype.ext h))
  · change ∑ i : {i // f i ≠ 0}, f i = 1
    rw [← Finset.sum_subtype (Finset.univ.filter (fun i => f i ≠ 0)) (by simp)]
    exact (Finset.sum_filter_of_ne (fun _ _ => id)).trans hf.complete

private def entry (e : ι → R) (a : R) (i j : ι) : R := e i * a * e j

section Elimination

variable (he : CompleteOrthogonalIdempotents e) (hcu : ∀ i, CU (e i))

include he

private theorem entry_left (a : R) (i j : ι) : e i * entry e a i j = entry e a i j := by
  simp only [entry, ← mul_assoc, (he.idem i).eq]

private theorem entry_right (a : R) (i j : ι) : entry e a i j * e j = entry e a i j := by
  simp only [entry, mul_assoc, (he.idem j).eq]

private theorem row_sum (a : R) (i : ι) : (∑ j, entry e a i j) = e i * a := by
  rw [show (∑ j, entry e a i j) = e i * a * (∑ j, e j) by simp only [entry, Finset.mul_sum],
    he.complete, mul_one]

private theorem col_sum (a : R) (j : ι) : (∑ i, entry e a i j) = a * e j := by
  simp only [entry, ← Finset.sum_mul, he.complete, one_mul]

private theorem zero_row_of_notMem {s t : Finset ι} {a : R} (ha : Supp e s t a)
    {i : ι} (hi : i ∉ s) : e i * a = 0 := by
  rw [← row_sum he]
  exact Finset.sum_eq_zero fun j _ => by_contra fun h => hi (ha i j h).1

private theorem zero_col_of_notMem {s t : Finset ι} {a : R} (ha : Supp e s t a)
    {j : ι} (hj : j ∉ t) : a * e j = 0 := by
  rw [← col_sum he]
  exact Finset.sum_eq_zero fun i _ => by_contra fun h => hj (ha i j h).2

/-- A choice of independent pivots together with the two ways to test the kernels
of the original matrix by means of those pivots. -/
private structure Reduction (e : ι → R) (s t : Finset ι) (a : R) where
  col : ι → ι
  piv : ι → R
  col_mem : ∀ i ∈ s, col i ∈ t
  inj : Set.InjOn col (s : Set ι)
  left : ∀ i ∈ s, e i * piv i = piv i
  right : ∀ i ∈ s, piv i * e (col i) = piv i
  good : ∀ i ∈ s, piv i ∉ singularIdeal R
  left_kernel : ∀ x, x * a = 0 → ∀ i ∈ s, x * e i = 0
  right_kernel :
    (∀ i ∈ s, SerialOre.GL e (col i) (piv i)) → ∀ x, a * x = 0 → ∀ j ∈ t, e j * x = 0

include hcu

private theorem exists_pivot {s t : Finset ι} {a : R} (ha : Supp e s t a)
    (h0 : ∀ i, e i ≠ 0) (hs : s.Nonempty)
    (hk : ∀ x, π (x * a) = 0 → ∀ i ∈ s, π (x * e i) = 0) :
    ∃ i ∈ s, ∃ j ∈ t, entry e a i j ∉ Z ∧ ∀ l ∈ s, ∃ c, entry e a l j = c * entry e a i j := by
  classical
  obtain ⟨k, hkS⟩ := hs
  have hm : π (e k * a) ≠ 0 := fun h => h0 k (eq_zero_of_idem_mem_singularIdeal (he.idem k)
    (pi_eq_zero.mp (by simpa only [(he.idem k).eq] using hk (e k) h k hkS)))
  have hentry : ∃ j, π (entry e a k j) ≠ 0 := by
    by_contra! hall
    apply hm
    rw [← row_sum he, map_sum]
    exact Finset.sum_eq_zero fun j _ => hall j
  obtain ⟨j, hj⟩ := hentry
  have hkj : entry e a k j ≠ 0 := fun h => hj (by rw [h, map_zero])
  let : Nonempty {i // i ∈ s} := ⟨⟨k, hkS⟩⟩
  obtain ⟨i, hi⟩ := exists_max_of_comparable (fun i : {i // i ∈ s} => op (entry e a i j))
    (fun l m => by
      rcases hcu j _ _ (entry_right he a l j) (entry_right he a m j) with ⟨c, hc⟩ | ⟨c, hc⟩
      · exact Or.inl ⟨op c, congrArg op hc⟩
      · exact Or.inr ⟨op c, congrArg op hc⟩)
  have hdominates (l : ι) (hl : l ∈ s) : ∃ c, entry e a l j = c * entry e a i j := by
    obtain ⟨c, hc⟩ := hi ⟨l, hl⟩
    exact ⟨unop c, congrArg unop hc⟩
  refine ⟨i, i.property, j, (ha k j hkj).2, ?_, hdominates⟩
  intro hz
  obtain ⟨c, hc⟩ := hdominates k hkS
  exact hj (pi_eq_zero.mpr (hc.symm ▸ (singularIdeal R).mul_mem_left c _ hz))

/-- Clear a column at a maximal nonsingular pivot and recurse on the complementary rows and
columns. The coefficients in the pivot column determine the left kernel first. For the right
kernel the complementary rows determine all other column coordinates before the pivot does. -/
private theorem permute_pivots (h0 : ∀ i, e i ≠ 0) (s : Finset ι) :
    ∀ (t : Finset ι) (a : R), s.card = t.card → Supp e s t a →
      (∀ x, π (x * a) = 0 → ∀ i ∈ s, π (x * e i) = 0) →
      Nonempty (Reduction e s t a) := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    intro t a hcard ha hk
    rcases s.eq_empty_or_nonempty with rfl | hs
    · have ht : t = ∅ := Finset.card_eq_zero.mp (by simpa using hcard.symm)
      subst t
      exact ⟨⟨id, 0, by simp, by simp [Set.InjOn], by simp, by simp, by simp, by simp, by simp⟩⟩
    obtain ⟨i, hi, j, hj, hp, hdom⟩ := exists_pivot he hcu ha h0 hs hk
    let S := s.erase i
    let T := t.erase j
    let p := entry e a i j
    choose c hc using fun k : {k // k ∈ s} => hdom k k.property
    let n := fun k : {k // k ∈ s} => e k * c k * e i
    let N := ∑ k : {k // k ∈ S}, n ⟨k, Finset.mem_of_mem_erase k.property⟩
    have hnR (k : {k // k ∈ s}) : n k * e i = n k := by
      simp only [n, mul_assoc, (he.idem i).eq]
    have hNR : N * e i = N := by simp only [N, Finset.sum_mul, hnR]
    have hNe (k : ι) (hki : k ≠ i) : N * e k = 0 := by
      rw [← hNR, mul_assoc, he.ortho hki.symm, mul_zero]
    have hrowN (k : ι) (hkS : k ∈ S) : e k * N = n ⟨k, Finset.mem_of_mem_erase hkS⟩ := by
      rw [Finset.mul_sum, Finset.sum_eq_single (⟨k, hkS⟩ : {k // k ∈ S})]
      · simp only [n, ← mul_assoc, (he.idem k).eq]
      · intro l _ hl
        simp only [n, ← mul_assoc, he.ortho (fun h => hl (Subtype.ext h.symm)), zero_mul]
      · simp
    have houtN (k : ι) (hkS : k ∉ S) : e k * N = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun l _ => by
        have hkl : k ≠ (l : ι) := fun h => hkS (h.symm ▸ l.property)
        simp only [n, ← mul_assoc, he.ortho hkl, zero_mul]
    have hiS : i ∉ S := Finset.notMem_erase _ _
    have hNN : N * N = 0 := by
      calc
        N * N = (N * e i) * N := by rw [hNR]
        _ = 0 := by rw [mul_assoc, houtN i hiS, mul_zero]
    let v := 1 - N
    let y := v * a
    have hy_proj (k : ι) (hkS : k ∈ S) : e k * y * e j = 0 := by
      calc
        _ = entry e a k j - (e k * N) * (e i * a * e j) := by
          simp only [y, v, sub_mul, one_mul, mul_sub]
          congr 1
          conv_lhs => rw [show N = N * e i from hNR.symm]
          simp only [mul_assoc]
        _ = 0 := by
          rw [hrowN k hkS, sub_eq_zero]
          change entry e a k j = (e k * c ⟨k, Finset.mem_of_mem_erase hkS⟩ * e i) * p
          rw [show (e k * c ⟨k, Finset.mem_of_mem_erase hkS⟩ * e i) * p =
              e k * (c ⟨k, Finset.mem_of_mem_erase hkS⟩ * p) by
            rw [mul_assoc (e k * _), entry_left he, mul_assoc]]
          rw [← hc ⟨k, Finset.mem_of_mem_erase hkS⟩, entry_left he]
    have hye (k : ι) (hkS : k ∉ S) : e k * y = e k * a := by
      simp only [y, ← mul_assoc, v, mul_sub, mul_one, houtN k hkS, sub_zero]
    have hy_col : y * e j = p := by
      rw [← col_sum he, Finset.sum_eq_single i]
      · dsimp only [entry, p]
        rw [hye i hiS]
      · intro k _ hki
        by_cases hkS : k ∈ S
        · exact hy_proj k hkS
        · have hks : k ∉ s := fun hks => hkS (Finset.mem_erase.mpr ⟨hki, hks⟩)
          change e k * y * e j = 0
          rw [hye k hkS, zero_row_of_notMem he ha hks, zero_mul]
      · simp
    let d := (1 - e i) * y
    have hd_row (k : ι) (hki : k ≠ i) : e k * d = e k * y := by
      simp only [d, ← mul_assoc, mul_sub, mul_one, he.ortho hki, sub_zero]
    have hd_row_i : e i * d = 0 := by
      simp only [d, ← mul_assoc, mul_sub, mul_one, (he.idem i).eq, sub_self, zero_mul]
    have hd_col : d * e j = 0 := by
      rw [show d * e j = (1 - e i) * (y * e j) by simp only [d, mul_assoc],
        hy_col, sub_mul, one_mul, entry_left he, sub_self]
    have hd : Supp e S T d := by
      intro k l hz
      refine ⟨?_, ?_⟩
      · by_contra hkS
        by_cases hki : k = i
        · subst k
          exact hz (by rw [hd_row_i, zero_mul])
        · have hks : k ∉ s := fun hks => hkS (Finset.mem_erase.mpr ⟨hki, hks⟩)
          exact hz (by rw [hd_row k hki, hye k hkS, zero_row_of_notMem he ha hks, zero_mul])
      · by_contra hlT
        by_cases hlj : l = j
        · subst l
          exact hz (by rw [mul_assoc, hd_col, mul_zero])
        · have hlt : l ∉ t := fun hlt => hlT (Finset.mem_erase.mpr ⟨hlj, hlt⟩)
          exact hz (by
            simp only [d, y, mul_assoc, zero_col_of_notMem he ha hlt, mul_zero])
    have hvR (k : ι) (hki : k ≠ i) : v * e k = e k := by
      simp only [v, sub_mul, one_mul, hNe k hki, sub_zero]
    have hd_cancel : ∀ x, π (x * d) = 0 → ∀ k ∈ S, π (x * e k) = 0 := by
      intro x hx k hkS
      have hki := (Finset.mem_erase.mp hkS).1
      have ht := hk (x * (1 - e i) * v) (by simpa only [d, y, mul_assoc] using hx) k
        (Finset.mem_of_mem_erase hkS)
      rw [mul_assoc _ v, hvR k hki, mul_assoc x, sub_mul, one_mul, he.ortho hki.symm, sub_zero] at ht
      exact ht
    have hcST : S.card = T.card := by
      simp only [S, T, Finset.card_erase_of_mem hi, Finset.card_erase_of_mem hj, hcard]
    obtain ⟨q⟩ := ih S (Finset.erase_ssubset hi) T d hcST hd hd_cancel
    let col := Function.update q.col i j
    let piv := Function.update q.piv i p
    have plt : ∀ k ∈ S, piv k = q.piv k :=
      fun k hk => Function.update_of_ne (Finset.mem_erase.mp hk).1 _ _
    have clt : ∀ k ∈ S, col k = q.col k :=
      fun k hk => Function.update_of_ne (Finset.mem_erase.mp hk).1 _ _
    refine ⟨⟨col, piv, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro k hks
      by_cases hki : k = i
      · subst k; simpa [col] using hj
      · have hkS := Finset.mem_erase.mpr ⟨hki, hks⟩
        rw [clt k hkS]
        exact Finset.mem_of_mem_erase (q.col_mem k hkS)
    · intro k hk l hl hkl
      change k ∈ s at hk
      change l ∈ s at hl
      by_cases hki : k = i
      · subst k
        by_contra hli
        have hlS := Finset.mem_erase.mpr ⟨Ne.symm hli, hl⟩
        have hn := (Finset.mem_erase.mp (q.col_mem l hlS)).1
        exact hn (by simpa [col, clt l hlS] using hkl.symm)
      · have hkS := Finset.mem_erase.mpr ⟨hki, hk⟩
        by_cases hli : l = i
        · subst l
          have hn := (Finset.mem_erase.mp (q.col_mem k hkS)).1
          exact (hn (by simpa [col, clt k hkS] using hkl)).elim
        · have hlS := Finset.mem_erase.mpr ⟨hli, hl⟩
          exact q.inj hkS hlS ((clt k hkS).symm.trans (hkl.trans (clt l hlS)))
    · intro k hks
      by_cases hki : k = i
      · subst k; simpa [piv, p] using entry_left he a i j
      · have hkS := Finset.mem_erase.mpr ⟨hki, hks⟩
        rw [plt k hkS]
        exact q.left k hkS
    · intro k hks
      by_cases hki : k = i
      · subst k; simpa [col, piv, p] using entry_right he a i j
      · have hkS := Finset.mem_erase.mpr ⟨hki, hks⟩
        rw [plt k hkS, clt k hkS]
        exact q.right k hkS
    · intro k hks
      by_cases hki : k = i
      · subst k; simpa [piv, p] using hp
      · have hkS := Finset.mem_erase.mpr ⟨hki, hks⟩
        rw [plt k hkS]
        exact q.good k hkS
    · intro x hx k hk
      let z := x * (1 + N)
      have hzv : z * v = x := by
        rw [show z * v = x * ((1 + N) * (1 - N)) by simp only [z, v, mul_assoc]]
        simp only [mul_sub, add_mul, one_mul, mul_one, hNN, add_zero, add_sub_cancel_right, mul_one]
      have hzy : z * y = 0 := by rw [show z * y = (z * v) * a by simp only [y, mul_assoc], hzv, hx]
      have hzi : z * e i = 0 := column_cancel_of_not_mem_singularIdeal (he.idem i) (hcu i)
        (entry_left he a i j) hp (z * e i) (by rw [mul_assoc, (he.idem i).eq])
        (by
          rw [mul_assoc, entry_left he]
          change z * p = 0
          rw [← hy_col, ← mul_assoc, hzy, zero_mul])
      have hzd : z * d = 0 := by
        simp only [d, ← mul_assoc, mul_sub, mul_one, hzi, sub_zero, hzy]
      have hzs (l : ι) (hl : l ∈ s) : z * e l = 0 := by
        by_cases hli : l = i
        · simpa [hli] using hzi
        · exact q.left_kernel z hzd l (Finset.mem_erase.mpr ⟨hli, hl⟩)
      have hzN : z * N = 0 := by
        rw [Finset.mul_sum]
        exact Finset.sum_eq_zero fun l _ => by
          simp only [n, ← mul_assoc, hzs l (Finset.mem_of_mem_erase l.property), zero_mul]
      rw [← hzv]
      change z * (1 - N) * e k = 0
      rw [mul_sub, mul_one, hzN, sub_zero, hzs k hk]
    · intro hGL x hx k hk
      have hyx : y * x = 0 := by simp only [y, mul_assoc, hx, mul_zero]
      have hdx : d * x = 0 := by simp only [d, mul_assoc, hyx, mul_zero]
      have hQT (l : ι) (hl : l ∈ T) : e l * x = 0 :=
        q.right_kernel (fun m (hm : m ∈ S) => by
          rw [← plt m hm, ← clt m hm]
          exact hGL m (Finset.mem_of_mem_erase hm)) x hdx l hl
      by_cases hkj : k = j
      · subst k
        have hGLp : SerialOre.GL e j p := by simpa [col, piv] using hGL i hi
        refine hGLp _ (by rw [← mul_assoc, (he.idem j).eq]) ?_
        rw [← mul_assoc, entry_right he]
        have hproj : e i * y * x = ∑ l, (e i * y * e l) * x := by
          simp only [← Finset.sum_mul, ← Finset.mul_sum, he.complete, mul_one]
        rw [Finset.sum_eq_single j] at hproj
        · have hpj : e i * y * e j = p := by
            rw [mul_assoc, hy_col]
            exact entry_left he a i j
          rw [hpj, mul_assoc, hyx, mul_zero] at hproj
          exact hproj.symm
        · intro l _ hlj
          by_cases hlT : l ∈ T
          · simp only [mul_assoc, hQT l hlT, mul_zero]
          · have hlt : l ∉ t := fun hlt => hlT (Finset.mem_erase.mpr ⟨hlj, hlt⟩)
            simp only [y, mul_assoc, zero_col_of_notMem he ha hlt, mul_zero, zero_mul]
        · simp
      · exact hQT k (Finset.mem_erase.mpr ⟨hkj, hk⟩)


/-- The sum of the pivots is monomial and has zero left annihilator. A positive power is
diagonal, so semiprimeness gives zero right annihilator as well. The two kernel tests then
give regularity of the original element. -/
private theorem regular_of_quotient_regular_aux (h11 : P_11 R)
    (h0 : ∀ i, e i ≠ 0) {a : R} (ha : π a ∈ nonZeroDivisors (R ⧸ (singularIdeal R).asIdeal)) :
    a ∈ nonZeroDivisors R := by
  classical
  obtain ⟨q⟩ := permute_pivots he hcu h0 Finset.univ Finset.univ a rfl
    (fun _ _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
    (fun x hx i _ => by
      have hx' := (mem_nonZeroDivisors_iff.mp ha).2 (π x) (by simpa only [map_mul] using hx)
      rw [map_mul, hx', zero_mul])
  have hinj : Function.Injective q.col :=
    fun i j h => q.inj (Finset.mem_univ i) (Finset.mem_univ j) h
  let σ := Equiv.ofBijective q.col ⟨hinj, Finite.surjective_of_injective hinj⟩
  let d := ∑ i, q.piv i
  have hright (i : ι) : q.piv i * e (q.col i) = q.piv i := q.right i (Finset.mem_univ i)
  have hleft (i : ι) : e i * q.piv i = q.piv i := q.left i (Finset.mem_univ i)
  have hrow (i : ι) : e i * d = q.piv i := by
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · exact hleft i
    · intro j _ hji
      rw [← hleft j, ← mul_assoc, he.ortho hji.symm, zero_mul]
    · simp
  have hcol (i : ι) : d * e (q.col i) = q.piv i := by
    rw [Finset.sum_mul, Finset.sum_eq_single i]
    · exact hright i
    · intro j _ hji
      rw [← hright j, mul_assoc, he.ortho (fun h => hji (hinj h)), mul_zero]
    · simp
  have hdGR (x : R) (hx : x * d = 0) : x = 0 := by
    have hz (i : ι) : x * e i = 0 := by
      refine column_cancel_of_not_mem_singularIdeal (he.idem i) (hcu i) (hleft i)
        (q.good i (Finset.mem_univ i)) _ (by rw [mul_assoc, (he.idem i).eq]) ?_
      rw [mul_assoc, hleft, ← hcol, ← mul_assoc, hx, zero_mul]
    rw [← mul_one x, ← he.complete, Finset.mul_sum]
    exact Finset.sum_eq_zero fun i _ => hz i
  have hpowGR (n : ℕ) (x : R) (hx : x * d ^ n = 0) : x = 0 := by
    induction n generalizing x with
    | zero => simpa using hx
    | succ n ih =>
      apply hdGR
      apply ih
      simpa only [pow_succ', ← mul_assoc] using hx
  let w := d ^ orderOf σ
  have hdiag (i j : ι) (hij : i ≠ j) : e i * w * e j = 0 := by
    apply pow_of_perm σ (x := d) (fun i j hj => ?_) (fun i j hij => he.ortho hij)
      he.complete (fun k => (he.idem k).eq) (orderOf σ) i j (by
        simpa [pow_orderOf_eq_one] using hij.symm)
    change j ≠ q.col i at hj
    rw [hrow, ← hright i, mul_assoc, he.ortho hj.symm, mul_zero]
  have hwrow (i : ι) : e i * w = entry e w i i := by
    rw [← row_sum he, Finset.sum_eq_single i]
    · intro j _ hj
      exact hdiag i j hj.symm
    · simp
  have hwgood (i : ι) : entry e w i i ∉ Z := by
    intro hz
    have hAnn : leftAnnihilator {entry e w i i} = leftAnnihilator {e i} := by
      ext x
      simp only [mem_leftAnnihilator_singleton, ← hwrow, ← mul_assoc]
      refine ⟨fun h => hpowGR (orderOf σ) _ h, fun h => ?_⟩
      rw [h, zero_mul]
    have hmem : e i ∈ Z := by
      rw [mem_singularIdeal, ← hAnn]
      exact mem_singularIdeal.mp hz
    exact h0 i (eq_zero_of_idem_mem_singularIdeal (he.idem i) hmem)
  have hdGL (x : R) (hx : d * x = 0) : x = 0 := by
    have hwx : w * x = 0 := by
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (orderOf_pos σ).ne'
      change d ^ orderOf σ * x = 0
      rw [hn, pow_succ, mul_assoc, hx, mul_zero]
    have hz (i : ι) : e i * x = 0 := by
      apply good_corner h11 (he.idem i) (hcu i) (entry_right he w i i)
        (hwgood i) (e i * x)
      · rw [← mul_assoc, (he.idem i).eq]
      · rw [← mul_assoc, entry_right he, ← hwrow, mul_assoc, hwx, mul_zero]
    rw [← one_mul x, ← he.complete, Finset.sum_mul]
    exact Finset.sum_eq_zero fun i _ => hz i
  have hGL (i : ι) : SerialOre.GL e (q.col i) (q.piv i) := by
    intro x hx hxp
    apply hdGL
    calc
      d * x = d * (e (q.col i) * x) := by rw [hx]
      _ = 0 := by rw [← mul_assoc, hcol, hxp]
  rw [mem_nonZeroDivisors_iff]
  constructor
  · intro x hx
    rw [← one_mul x, ← he.complete, Finset.sum_mul]
    exact Finset.sum_eq_zero fun j _ =>
      q.right_kernel (fun i _ => hGL i) x hx j (Finset.mem_univ j)
  · intro x hx
    rw [← mul_one x, ← he.complete, Finset.mul_sum]
    exact Finset.sum_eq_zero fun i _ => q.left_kernel x hx i (Finset.mem_univ i)

end Elimination

private theorem regular_of_quotient_regular (h11 : P_11 R) (h77 : P_77.left R)
    {a : R} (ha : π a ∈ nonZeroDivisors (R ⧸ (singularIdeal R).asIdeal)) :
    a ∈ nonZeroDivisors R := by
  obtain ⟨κ, _, f, hf, hf0, hcu⟩ := exists_nonzero_family h77
  exact regular_of_quotient_regular_aux hf hcu h11 hf0 ha

end SerialSemiprimeOre

open SerialSemiprimeOre SerialOre SerialOreReversal in
/-- Semiprime left serial rings satisfy the left Ore condition. The proof lifts an Ore
equation from the left nonsingular serial quotient and absorbs the singular error term. -/
@[dart_ring_theorem]
theorem T_101410 {R : Type u} [Ring R] : P_11 R ∧ P_77.left R → P_94.left R := by
  rintro ⟨h11, h77⟩
  let S := R ⧸ (singularIdeal R).asIdeal
  let π : R →+* S := Ideal.Quotient.mk _
  have hs_serial : P_77.left S := left_serial_singularQuotient h77
  have hs_nonsingular : P_73.left S := isLeftNonsingular_singularQuotient h77
  have hs_hereditary : P_71.left S := P_71_left_of_P_73_left_of_P_77_left ⟨hs_nonsingular, hs_serial⟩
  obtain ⟨ore⟩ := T_100756 ⟨hs_hereditary, P_85_left_of_P_77_left hs_serial⟩
  apply P_94_left_of_forall_exists
  intro a s hs
  let s' : nonZeroDivisors S := ⟨π s, map_mem_nonZeroDivisors_singularQuotient h77 hs⟩
  obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (ore.oreDenom (π a) s' : S)
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (ore.oreNum (π a) s')
  change π t = _ at ht
  change π b = _ at hb
  have htreg : t ∈ nonZeroDivisors R :=
    regular_of_quotient_regular h11 h77 (ht.symm ▸ (ore.oreDenom (π a) s').property)
  have herr : t * a - b * s ∈ singularIdeal R := by
    apply pi_eq_zero.mp
    change π (t * a - b * s) = 0
    rw [map_sub, map_mul, map_mul, ht, hb, sub_eq_zero]
    exact ore.ore_eq (π a) s'
  obtain ⟨z, _, hz⟩ := exists_singular_mul_regular h77 herr hs
  exact ⟨t, htreg, z + b, by rw [add_mul, hz, sub_add_cancel]⟩

/-- Semiprime right serial rings satisfy the right Ore condition. -/
theorem T_101410_right {R : Type u} [Ring R] : P_11 R ∧ P_77.right R → P_94.right R :=
  fun ⟨h11, h77⟩ => T_101410 (R := Rᵐᵒᵖ) ⟨P_11.symmetric h11, h77⟩

end DartLean
