module

public import DartLean.Slop.Rings.R_200.Def

@[expose] public noncomputable section

/-! # `RING_000200`: inverses in Makar-Limanov's skew field

Makar-Limanov (1985) §1, p. 119 ("`A_{m,n}` is a skew field"), and Kolesnikov (2000) §1 (and the
valuation estimate (1.2), p. 380): a nonzero `a ∈ A_{m,n}` with leading monomial `g` and leading
coefficient `α` satisfies `a ∗ (α⁻¹ g⁻¹) = 1 - w` where every monomial of `w` is `> 1` in
Makar-Limanov's order (i.e. `> 0` in `Γ`), because the `i`-th term of the twisted product carries a
monomial of the weights with `p₁`-exponent `-i` and all weight monomials are `> 0` (1.2).  Then
`1 - w` has the right inverse `∑_k w^{∗k}`: the twisted powers are supported in the `≥ k`-fold sums
of the PWO set `supp w ∪ {weight monomials}` of positive elements, so the family is summable, and
the twisted product is continuous in its second argument (`twN_hsum_right`).  Everything stays in
`A_{m,n}`.  Since every nonzero element has a right inverse, the ring is a division ring
(`isUnit_of_forall_right_inv`).
-/

namespace DartLean.R_200

open HahnSeries Finset SummableFamily
open scoped Pointwise

variable {F : Type*} [Field F]

/-! ### Positivity of the weight monomials -/

theorem Wset_pos {m : ℕ} {g : Γ} (hg : g ∈ Wset F m) : 0 < g := by
  simp only [Wset, Set.mem_iUnion] at hg
  obtain ⟨⟨k, b⟩, hkb, hx⟩ := hg
  have hk : k < 2 * m := by simpa using (Finset.mem_product.1 hkb).1
  obtain ⟨-, h0, h1⟩ := w_support b hk g hx
  cases b
  · exact pos_of_exps_zero_neg (by simp [h0])
  · exact pos_of_exps_one_neg (by simpa using h0) (by simp [h1])

theorem Mset_nonneg {m : ℕ} {t : Γ} (ht : t ∈ Mset F m) : 0 ≤ t := by
  induction ht using AddSubmonoid.closure_induction with
  | mem x hx => exact (Wset_pos hx).le
  | zero => exact le_rfl
  | add x y _ _ hx hy => exact add_nonneg hx hy

theorem Wset_isPWO (m : ℕ) : (Wset F m).IsPWO :=
  (Mset_isPWO (F := F) m).mono AddSubmonoid.subset_closure

/-! ### Supports of the twisted product -/

theorem twN_support_subset (m : ℕ) (b : Bool) (x y : F⟦Γ⟧) :
    (twN m b x y).support ⊆ x.support + y.support + Mset F m := by
  intro g hg
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (SummableFamily.support_hsum_subset hg)
  obtain ⟨p, hp, t, ht, rfl, -⟩ := Bnd_twTerm m b (Bnd_self m x) (Bnd_self m y) i g hi
  exact Set.add_mem_add hp ht

/-! ### Continuity of the twisted product in the second argument -/

/-- A two-index family with a degree bound in the first index, and the second index running over a
summable family. -/
def mkFam2 {α : Type*} (m : ℕ) (f : ℕ × α → F⟦Γ⟧) (P : Set Γ) (hP : P.IsPWO)
    (s : SummableFamily Γ F α) (h : ∀ ik, Bnd m (f ik) (P + (s ik.2).support) ik.1) :
    SummableFamily Γ F (ℕ × α) where
  toFun := f
  isPWO_iUnion_support' := ((hP.add s.isPWO_iUnion_support).add (Mset_isPWO (F := F) m)).mono <|
    Set.iUnion_subset fun ik g hg => by
      obtain ⟨p, hp, t, ht, rfl, -⟩ := h ik g hg
      exact Set.add_mem_add (Set.add_subset_add_left
        (Set.subset_iUnion (fun a => (s a).support) ik.2) hp) ht
  finite_co_support' g := by
    by_cases hPn : P.Nonempty
    · have hA := Set.AddAntidiagonal.finite_of_isPWO (hP.add (Mset_isPWO (F := F) m))
        s.isPWO_iUnion_support g
      refine (hA.biUnion fun cb _ =>
        (Set.finite_Iic ⌈exps (hP.isWF.min hPn) 0 - exps cb.1 0⌉₊).prod
          (s.finite_co_support cb.2)).subset ?_
      rintro ⟨i, k⟩ hik
      obtain ⟨pb, hpb, t, ht, hg, htd⟩ := h (i, k) g hik
      obtain ⟨p, hp, b, hb, rfl⟩ := Set.mem_add.1 hpb
      refine Set.mem_biUnion (x := (p + t, b))
        ⟨Set.add_mem_add hp ht, Set.mem_iUnion.2 ⟨k, hb⟩, by rw [hg]; exact add_right_comm p t b⟩
        ⟨?_, hb⟩
      have hle : exps p 0 ≤ exps (hP.isWF.min hPn) 0 := exps_zero_anti (hP.isWF.min_le hPn hp)
      change i ≤ _
      refine Nat.cast_le.1 (le_trans ?_ (Nat.le_ceil _))
      rw [exps_add, _root_.add_apply, htd]
      linarith
    · refine Set.finite_empty.subset fun ik hik => ?_
      obtain ⟨pb, hpb, -⟩ := h ik g hik
      obtain ⟨p, hp, -⟩ := Set.mem_add.1 hpb
      exact hPn ⟨p, hp⟩

@[simp] theorem mkFam2_apply {α : Type*} (m : ℕ) (f : ℕ × α → F⟦Γ⟧) (P : Set Γ) (hP)
    (s : SummableFamily Γ F α) (h) (ik : ℕ × α) : mkFam2 m f P hP s h ik = f ik := rfl

/-- The family of row sums of a summable family on `α × β`. -/
def rowSum {α β : Type*} (s : SummableFamily Γ F (α × β)) : SummableFamily Γ F α where
  toFun a := (row s a).hsum
  isPWO_iUnion_support' := s.isPWO_iUnion_support.mono <| Set.iUnion_subset fun a g hg => by
    obtain ⟨b, hb⟩ := Set.mem_iUnion.1 (SummableFamily.support_hsum_subset hg)
    exact Set.mem_iUnion.2 ⟨(a, b), hb⟩
  finite_co_support' g := ((s.finite_co_support g).image Prod.fst).subset fun a ha => by
    obtain ⟨b, hb⟩ : ∃ b, (s (a, b)).coeff g ≠ 0 := by
      by_contra hc
      push Not at hc
      exact ha (by rw [HahnSeries.SummableFamily.coeff_hsum]; simp [hc])
    exact ⟨(a, b), hb, rfl⟩

theorem rowSum_apply {α β : Type*} (s : SummableFamily Γ F (α × β)) (a : α) :
    rowSum s a = (row s a).hsum := rfl

/-- Continuity of `x ∗ ·`: the family `k ↦ x ∗ sₖ` is summable with sum `x ∗ ∑ₖ sₖ`. -/
theorem twN_hsum_right {α : Type*} (m : ℕ) (b : Bool) (x : F⟦Γ⟧) (s : SummableFamily Γ F α) :
    ∃ u : SummableFamily Γ F α, (∀ k, u k = twN m b x (s k)) ∧ u.hsum = twN m b x s.hsum := by
  let V : SummableFamily Γ F (ℕ × α) :=
    mkFam2 m (fun ik => twTerm F m b x (s ik.2) ik.1) x.support x.isPWO_support s
      (fun ik => (Bnd_twTerm m b (Bnd_self m x) (Bnd_self m (s ik.2)) ik.1).deg (by simp))
  let V' := V.Equiv (Equiv.prodComm ℕ α)
  refine ⟨rowSum V', fun k => hsum_congr fun i => rfl, ?_⟩
  rw [hsum_row V' (rowSum V') (fun _ => rfl), hsum_equiv]
  refine (hsum_row V (twFam m b x s.hsum) fun i => ?_).symm
  let c : F⟦Γ⟧ := C ((i.factorial : F)⁻¹) * (DN F b (2 * m) ^ i) x
  have hr : (row V i).hsum = (c • (DNfam (!b) (2 * m))^[i] s).hsum := hsum_congr fun k => by
    simp only [row_apply, V, mkFam2_apply, twTerm, HahnSeries.SummableFamily.smul_apply,
      HahnSeries.of_symm_smul_of_eq_mul, DNfam_iterate_apply, c, C_smul_eq]
    ring
  rw [hr, HahnSeries.SummableFamily.hsum_smul, hsum_DNfam_iterate]
  simp only [twFam, mkFam_apply, twTerm, c, C_smul_eq]
  ring

theorem twN_neg_left (m : ℕ) (b : Bool) (x y : F⟦Γ⟧) : twN m b (-x) y = -twN m b x y := by
  have h := twN_add_left m b x (-x) y
  rw [add_neg_cancel, twN_zero_left] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem twN_sub_left (m : ℕ) (b : Bool) (x y z : F⟦Γ⟧) :
    twN m b (x - y) z = twN m b x z - twN m b y z := by
  rw [sub_eq_add_neg, twN_add_left, twN_neg_left, ← sub_eq_add_neg]

/-! ### Iterated sums of a set of positive elements -/

/-- `sumPow T n`: the `n`-fold sums of elements of `T`. -/
def sumPow (T : Set Γ) : ℕ → Set Γ
  | 0 => {0}
  | n + 1 => T + sumPow T n

theorem sumPow_add {T : Set Γ} : ∀ {i j : ℕ} {x y : Γ}, x ∈ sumPow T i → y ∈ sumPow T j →
    x + y ∈ sumPow T (i + j)
  | 0, j, x, y, hx, hy => by
    rw [Set.mem_singleton_iff.1 hx, zero_add, zero_add]; exact hy
  | i + 1, j, x, y, hx, hy => by
    obtain ⟨t, ht, x', hx', rfl⟩ := Set.mem_add.1 hx
    rw [show i + 1 + j = (i + j) + 1 by omega]
    have := Set.add_mem_add ht (sumPow_add hx' hy)
    rwa [← add_assoc] at this

theorem sumPow_subset_closure (T : Set Γ) : ∀ n, sumPow T n ⊆ AddSubmonoid.closure T
  | 0 => by simp [sumPow, zero_mem]
  | n + 1 => by
    intro _ h
    obtain ⟨t, ht, x, hx, rfl⟩ := Set.mem_add.1 h
    exact add_mem (AddSubmonoid.subset_closure ht) (sumPow_subset_closure T n hx)

theorem isPWO_iUnion_sumPow {T : Set Γ} (hT : T.IsPWO) (hpos : ∀ t ∈ T, 0 < t) :
    (⋃ n, sumPow T n).IsPWO :=
  (hT.addSubmonoid_closure fun t ht => (hpos t ht).le).mono
    (Set.iUnion_subset fun n => sumPow_subset_closure T n)

/-- A given element is an `n`-fold sum of elements of a PWO set of positive elements for only
finitely many `n`. -/
theorem sumPow_finite {T : Set Γ} (hT : T.IsPWO) (hpos : ∀ t ∈ T, 0 < t) (g : Γ) :
    {n | g ∈ sumPow T n}.Finite := by
  have hU := isPWO_iUnion_sumPow hT hpos
  by_cases hg : g ∈ ⋃ n, sumPow T n
  swap
  · exact Set.finite_empty.subset fun n hn => hg (Set.mem_iUnion.2 ⟨n, hn⟩)
  refine hU.isWF.induction (P := fun y => {n | y ∈ sumPow T n}.Finite) hg fun y _ hy => ?_
  refine (((Set.AddAntidiagonal.finite_of_isPWO hT hU y).biUnion fun tz htz =>
    hy tz.2 htz.2.1 ?_).image Nat.succ |>.union (Set.finite_singleton 0)).subset ?_
  · obtain ⟨ht, -, he⟩ := htz
    rw [← he]
    exact lt_add_of_pos_left _ (hpos _ ht)
  · rintro (_ | n) hn
    · exact Or.inr rfl
    · obtain ⟨t, ht, z, hz, rfl⟩ := Set.mem_add.1 hn
      exact Or.inl ⟨n, Set.mem_biUnion (x := (t, z))
        ⟨ht, Set.mem_iUnion.2 ⟨n, hz⟩, rfl⟩ hz, rfl⟩

/-! ### Twisted powers and the geometric series -/

/-- Twisted powers `w^{∗k}`. -/
def tpow (m : ℕ) (b : Bool) (w : F⟦Γ⟧) : ℕ → F⟦Γ⟧
  | 0 => 1
  | k + 1 => twN m b w (tpow m b w k)

/-- The monomials of `w` together with the weight monomials. -/
def Tset (m : ℕ) (w : F⟦Γ⟧) : Set Γ := w.support ∪ Wset F m

theorem Tset_isPWO (m : ℕ) (w : F⟦Γ⟧) : (Tset m w).IsPWO :=
  w.isPWO_support.union (Wset_isPWO m)

theorem Tset_pos {m : ℕ} {w : F⟦Γ⟧} (hw : ∀ g ∈ w.support, 0 < g) : ∀ t ∈ Tset m w, 0 < t :=
  fun t ht => ht.elim (hw t) Wset_pos

theorem Mset_subset_sumPow (m : ℕ) (w : F⟦Γ⟧) {t : Γ} (ht : t ∈ Mset F m) :
    ∃ j, t ∈ sumPow (Tset m w) j := by
  induction ht using AddSubmonoid.closure_induction with
  | mem x hx => exact ⟨1, x, Or.inr hx, 0, rfl, add_zero x⟩
  | zero => exact ⟨0, rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := hy
    exact ⟨i + j, sumPow_add hi hj⟩

theorem tpow_support (m : ℕ) (b : Bool) (w : F⟦Γ⟧) :
    ∀ k, ∀ g ∈ (tpow m b w k).support, ∃ n, k ≤ n ∧ g ∈ sumPow (Tset m w) n
  | 0, g, hg => ⟨0, le_rfl, by
      have : g ∈ (single (0 : Γ) (1 : F)).support := by rwa [single_zero_one]
      exact supp_single g this⟩
  | k + 1, g, hg => by
    obtain ⟨ac, hac, t, ht, rfl⟩ := Set.mem_add.1 (twN_support_subset m b w _ hg)
    obtain ⟨a, ha, c, hc, rfl⟩ := Set.mem_add.1 hac
    obtain ⟨n, hkn, hcn⟩ := tpow_support m b w k c hc
    obtain ⟨j, hj⟩ := Mset_subset_sumPow m w ht
    refine ⟨n + j + 1, by omega, ?_⟩
    have := Set.add_mem_add (s := Tset m w) (Or.inl ha) (sumPow_add hcn hj)
    rwa [← add_assoc] at this

/-- The summable family of twisted powers of `w`, for `w` supported in the positive cone. -/
def geo (m : ℕ) (b : Bool) (w : F⟦Γ⟧) (hw : ∀ g ∈ w.support, 0 < g) : SummableFamily Γ F ℕ where
  toFun := tpow m b w
  isPWO_iUnion_support' := (isPWO_iUnion_sumPow (Tset_isPWO m w) (Tset_pos hw)).mono <|
    Set.iUnion_subset fun k g hg => by
      obtain ⟨n, -, hn⟩ := tpow_support m b w k g hg
      exact Set.mem_iUnion.2 ⟨n, hn⟩
  finite_co_support' g := by
    obtain ⟨N, hN⟩ := (sumPow_finite (Tset_isPWO m w) (Tset_pos hw) g).bddAbove
    refine (Set.finite_Iic N).subset fun k hk => ?_
    obtain ⟨n, hkn, hn⟩ := tpow_support m b w k g hk
    exact hkn.trans (hN hn)

@[simp] theorem geo_apply (m : ℕ) (b : Bool) (w : F⟦Γ⟧) (hw) (k : ℕ) :
    geo m b w hw k = tpow m b w k := rfl

/-- `(1 - w) ∗ ∑ₖ w^{∗k} = 1`. -/
theorem twN_one_sub_geo (m : ℕ) (b : Bool) (w : F⟦Γ⟧) (hw : ∀ g ∈ w.support, 0 < g) :
    twN m b (1 - w) (geo m b w hw).hsum = 1 := by
  obtain ⟨u, hu, huh⟩ := twN_hsum_right m b w (geo m b w hw)
  have hfam : geo m b w hw =
      u.embDomain ⟨Nat.succ, Nat.succ_injective⟩ + SummableFamily.single 0 1 := by
    ext1 k
    rcases k with _ | k
    · rw [HahnSeries.SummableFamily.add_apply,
        HahnSeries.SummableFamily.embDomain_of_notMem_range]
      · simp [tpow]
      · rintro ⟨j, hj⟩; exact Nat.succ_ne_zero j hj
    · have he : u.embDomain ⟨Nat.succ, Nat.succ_injective⟩ (k + 1) = u k :=
        HahnSeries.SummableFamily.embDomain_image (s := u) (f := ⟨Nat.succ, Nat.succ_injective⟩)
          (a := k)
      rw [HahnSeries.SummableFamily.add_apply, he]
      simp [hu, tpow]
  rw [twN_sub_left, twN_one_left, ← huh]
  conv_lhs => rw [hfam]
  rw [HahnSeries.SummableFamily.hsum_add, HahnSeries.SummableFamily.hsum_embDomain,
    HahnSeries.SummableFamily.hsum_single]
  abel

theorem tpow_support_G {m n : ℕ} (hn : n ≠ 0) {w : F⟦Γ⟧} (hw : w.support ⊆ G m n) :
    ∀ k, (tpow m true w k).support ⊆ G m n
  | 0 => one_support m n
  | k + 1 => twN_support hn hw (tpow_support_G hn hw k)

/-! ### Right inverses -/

/-- The leading-term computation: `a ∗ (α⁻¹ g⁻¹)` has constant term `1` and all other monomials
in the positive cone. -/
theorem twN_single_order {m : ℕ} {a : F⟦Γ⟧} (ha0 : a ≠ 0) :
    (∀ h ∈ (twN m true a (single (-a.order) (a.coeff a.order)⁻¹)).support, 0 ≤ h) ∧
      (twN m true a (single (-a.order) (a.coeff a.order)⁻¹)).coeff 0 = 1 := by
  set x : F⟦Γ⟧ := single (-a.order) (a.coeff a.order)⁻¹ with hx
  have hα : a.coeff a.order ≠ 0 := fun h => ha0 (coeff_order_eq_zero.1 h)
  have hdec : ∀ p ∈ a.support, ∀ q ∈ x.support, 0 ≤ p + q := fun p hp q hq => by
    rw [supp_single q hq, ← sub_eq_add_neg, sub_nonneg]
    exact order_le_of_coeff_ne_zero hp
  refine ⟨fun h hh => ?_, ?_⟩
  · obtain ⟨pq, hpq, t, ht, rfl⟩ := Set.mem_add.1 (twN_support_subset m true a x hh)
    obtain ⟨p, hp, q, hq, rfl⟩ := Set.mem_add.1 hpq
    exact add_nonneg (hdec p hp q hq) (Mset_nonneg ht)
  · rw [twN, HahnSeries.SummableFamily.coeff_hsum, finsum_eq_single _ 0]
    · simp only [twFam, mkFam_apply, twTerm, pow_zero, one_apply_eq_self,
        Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]
      rw [show (0 : Γ) = a.order + -a.order by abel, hx, coeff_mul_single_add,
        mul_inv_cancel₀ hα]
    · intro i hi
      by_contra hne
      obtain ⟨pq, hpq, t, ht, he, htd⟩ :=
        Bnd_twTerm m true (Bnd_self m a) (Bnd_self m x) i 0 hne
      obtain ⟨p, hp, q, hq, rfl⟩ := Set.mem_add.1 hpq
      have h1 := hdec p hp q hq
      have h2 := Mset_nonneg ht
      have ht0 : t = 0 := ((add_eq_zero_iff_of_nonneg_left h1 h2).1 he.symm).2
      rw [ht0] at htd
      simp only [exps_zero, FunLike.coe_zero, Pi.zero_apply, zero_add] at htd
      have : (i : ℚ) = 0 := by linarith
      exact hi (by exact_mod_cast this)

variable [CharZero F]

/-- Every nonzero `a ∈ A_{m,n}` has a right inverse in `A_{m,n}`. -/
theorem exists_twN_eq_one {m n : ℕ} (hn : n ≠ 0) {a : F⟦Γ⟧} (ha : a.support ⊆ G m n)
    (ha0 : a ≠ 0) : ∃ y : F⟦Γ⟧, y.support ⊆ G m n ∧ twN m true a y = 1 := by
  set x : F⟦Γ⟧ := single (-a.order) (a.coeff a.order)⁻¹ with hx
  have hα : a.coeff a.order ≠ 0 := fun h => ha0 (coeff_order_eq_zero.1 h)
  have hxs : x.support ⊆ G m n := fun h hh => by
    rw [supp_single h hh]; exact neg_mem (ha hα)
  obtain ⟨hnn, h0⟩ := twN_single_order (m := m) ha0
  set P := twN m true a x with hP
  have hPs : P.support ⊆ G m n := twN_support hn ha hxs
  set w := 1 - P with hw
  have hwpos : ∀ g ∈ w.support, 0 < g := by
    intro g hg
    have hg0 : g ≠ 0 := by
      rintro rfl
      exact hg (by rw [hw, coeff_sub, h0]; simp)
    rcases support_add_subset (x := 1) (y := -P) (by rwa [← sub_eq_add_neg]) with h | h
    · rw [← single_zero_one] at h; exact absurd (supp_single g h) hg0
    · rw [support_neg] at h; exact lt_of_le_of_ne (hnn g h) (Ne.symm hg0)
  have hws : w.support ⊆ G m n := fun g hg => by
    rcases support_add_subset (x := 1) (y := -P) (by rwa [← sub_eq_add_neg]) with h | h
    · exact one_support m n h
    · rw [support_neg] at h; exact hPs h
  have hinv : twN m true P (geo m true w hwpos).hsum = 1 := by
    have := twN_one_sub_geo m true w hwpos
    rwa [show 1 - w = P by rw [hw, sub_sub_cancel]] at this
  have hzs : (geo m true w hwpos).hsum.support ⊆ G m n := fun g hg => by
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (SummableFamily.support_hsum_subset hg)
    exact tpow_support_G hn hws k hk
  refine ⟨twN m true x (geo m true w hwpos).hsum, twN_support hn hxs hzs, ?_⟩
  rw [← twN_assoc, ← hP, hinv]

end DartLean.R_200
