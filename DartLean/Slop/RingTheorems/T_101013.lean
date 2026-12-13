module

public import DartLean.RingProperties.P_24.Def
public import DartLean.Slop.RingProperties.P_96.Def
public import DartLean.Slop.RingProperties.P_81.Def
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.QuasiFrobenius.KaschNonsingular
public import DartLean.Slop.RingTheorems.T_100996

@[expose] public section

universe u

namespace DartLean

/-! # `T_101013` — left quasi-duo ∧ left Kasch ∧ left ACCP ⟹ semilocal

**Proof** (`QuasiDuoKaschACCP.finite_maximal`), a chain of principal left ideals; the maximal left
ideals are two-sided, which is all that is used of commutativity in the commutative case.  Suppose
`M₀, M₁, …` are distinct maximal left ideals; by left quasi-duo they are two-sided.  Left Kasch
gives `yₙ ≠ 0` with `Mₙ yₙ = 0`; put `bₙ = y₀ + ⋯ + yₙ₋₁`.
1. For `i < n`, `Mᵢ + Mₙ = R`, so `1 = eᵢ + mᵢ` with `eᵢ ∈ Mᵢ`, `1 - eᵢ ∈ Mₙ`.  The product
   `c = e₀ ⋯ eₙ₋₁` lies in every `Mᵢ`, `i < n` (the `Mᵢ` are two-sided), and `1 - c ∈ Mₙ`
   (`1 - xy = (1 - x) + x(1 - y)`).
2. `(1 - c) bₙ₊₁ = bₙ`, so `R bₙ ⊆ R bₙ₊₁`.
3. If `bₙ₊₁ = r bₙ` then `yₙ = (r - 1) bₙ = c yₙ = c (r - 1) bₙ = 0`, since `c (r - 1)` lies in
   the two-sided `Mᵢ`, `i < n`, and so kills every `yᵢ`, `i < n`.
The chain `R b₁ ⊊ R b₂ ⊊ ⋯` contradicts left ACCP.  So `R` has finitely many maximal left ideals,
whose intersection is `J(R)`, and `R` is semilocal (`P_24_of_finite_maximal'`).

**Citation.**  No published source is known; the proof is this project's own. -/

namespace QuasiDuoKaschACCP

open KaschNonsingular

variable {R : Type u} [Ring R]

/-- A finite product whose factors are all `≡ 1` modulo a left ideal `M` is `≡ 1` modulo `M`. -/
theorem one_sub_prod_mem {M : Ideal R} :
    ∀ L : List R, (∀ x ∈ L, 1 - x ∈ M) → 1 - L.prod ∈ M
  | [], _ => by simp
  | x :: L, h => by
    have hx := h x List.mem_cons_self
    have hL := one_sub_prod_mem L fun y hy => h y (List.mem_cons_of_mem _ hy)
    have : 1 - (x :: L).prod = (1 - x) + x * (1 - L.prod) := by
      simp only [List.prod_cons]; noncomm_ring
    rw [this]
    exact add_mem hx (M.mul_mem_left _ hL)

/-- A finite product with a factor in a two-sided ideal `M` lies in `M`. -/
theorem prod_mem {M : Ideal R} (hM : ∀ x ∈ M, ∀ r : R, x * r ∈ M) :
    ∀ L : List R, (∃ x ∈ L, x ∈ M) → L.prod ∈ M
  | [], h => by simp at h
  | x :: L, ⟨z, hz, hzM⟩ => by
    rw [List.prod_cons]
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hM _ hzM _
    · exact M.mul_mem_left _ (prod_mem hM L ⟨z, hz, hzM⟩)

/-- **T_101013 core.**  A left quasi-duo, left Kasch ring with ACC on principal left ideals has only
finitely many maximal left ideals. -/
theorem finite_maximal (hqd : P_96.left R) (hk : P_81.left R) (hacc : P_88.left R) :
    {M : Ideal R | M.IsMaximal}.Finite := by
  classical
  have hacc' : WellFoundedGT {I : Ideal R // I.IsPrincipal} := hacc
  have hqd' : ∀ I : Ideal R, I.IsMaximal → ∀ x ∈ I, ∀ r : R, x * r ∈ I := hqd
  refine Set.not_infinite.mp fun hinf => ?_
  let e := hinf.natEmbedding
  let M : ℕ → Ideal R := fun n => (e n).val
  have hM : ∀ n, (M n).IsMaximal := fun n => (e n).property
  have hMinj : Function.Injective M := fun a b h => e.injective (Subtype.ext h)
  have hM2 : ∀ n, ∀ x ∈ M n, ∀ r : R, x * r ∈ M n := fun n => hqd' _ (hM n)
  choose y hy0 hy using fun n => exists_ne_zero_mul_eq_zero_of_kasch hk (hM n)
  -- `e n i ∈ M i` with `1 - e n i ∈ M n`, for `i ≠ n`
  have hpair : ∀ n i, i ≠ n → ∃ t : R, t ∈ M i ∧ 1 - t ∈ M n := by
    intro n i hin
    have htop : M i ⊔ M n = ⊤ := (hM i).coprime_of_ne (hM n) fun h => hin (hMinj h)
    obtain ⟨t, ht, m, hm, htm⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top (x := (1 : R)))
    exact ⟨t, ht, by rw [← htm, add_sub_cancel_left]; exact hm⟩
  choose! t ht ht1 using hpair
  let c : ℕ → R := fun n => ((List.range n).map (t n)).prod
  have hcM : ∀ n, ∀ i < n, c n ∈ M i := fun n i hi =>
    prod_mem (hM2 i) _ ⟨t n i, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩,
      ht n i (Nat.ne_of_lt hi)⟩
  have hc1 : ∀ n, 1 - c n ∈ M n := fun n => one_sub_prod_mem _ fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact ht1 n i (Nat.ne_of_lt (List.mem_range.mp hi))
  let b : ℕ → R := fun n => ∑ i ∈ Finset.range n, y i
  have hkill : ∀ n (z : R), (∀ i < n, z ∈ M i) → z * b n = 0 := fun n z hz => by
    simp only [b, Finset.mul_sum]
    exact Finset.sum_eq_zero fun i hi => hy i _ (hz i (Finset.mem_range.mp hi))
  have hyc : ∀ n, (1 - c n) * y n = 0 := fun n => hy n _ (hc1 n)
  have hstep : ∀ n, (1 - c n) * b (n + 1) = b n := by
    intro n
    simp only [b, Finset.sum_range_succ, mul_add, hyc, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [sub_mul, one_mul, hy i _ (hcM n i (Finset.mem_range.mp hi)), sub_zero]
  let I : ℕ → {I : Ideal R // I.IsPrincipal} := fun n => ⟨Ideal.span {b n}, ⟨b n, rfl⟩⟩
  have hlt : ∀ n, I n < I (n + 1) := by
    intro n
    have hle : Ideal.span {b n} ≤ Ideal.span {b (n + 1)} := by
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
      exact Ideal.mem_span_singleton'.mpr ⟨1 - c n, hstep n⟩
    refine lt_of_le_of_ne (show I n ≤ I (n + 1) from hle) fun heq => hy0 n ?_
    have hspan : Ideal.span {b n} = Ideal.span {b (n + 1)} := congrArg Subtype.val heq
    have hmem : b (n + 1) ∈ Ideal.span {b n} := hspan ▸ Ideal.mem_span_singleton_self _
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hmem
    have hyn : y n = (r - 1) * b n := by
      simp only [b, Finset.sum_range_succ] at hr
      rw [sub_mul, one_mul, hr]; abel
    have hcy : c n * y n = y n := by
      rw [← sub_eq_zero, ← neg_sub, ← one_sub_mul, hyc, neg_zero]
    rw [← hcy, hyn, ← mul_assoc]
    exact hkill n _ fun i hi => hM2 i _ (hcM n i hi) _
  obtain ⟨n, hn⟩ := wellFoundedGT_iff_monotone_chain_condition.1 hacc'
    ⟨I, monotone_nat_of_le_succ fun n => (hlt n).le⟩
  exact (hlt n).ne (hn (n + 1) n.le_succ)

end QuasiDuoKaschACCP

variable {R : Type u} [Ring R]

/-- **T_101013** (`2:96 ∧ 2:81 ∧ 2:88 ⟹ 0:24`): *a left quasi-duo, left Kasch ring with ACC on
principal left ideals is semilocal.* -/
@[dart_ring_theorem]
theorem T_101013 : P_96.left R ∧ P_81.left R ∧ P_88.left R → P_24 R := by
  rintro ⟨hqd, hk, hacc⟩
  have hfin := QuasiDuoKaschACCP.finite_maximal hqd hk hacc
  have : Finite {M : Ideal R | M.IsMaximal} := hfin.to_subtype
  refine KaschPInjSocle.P_24_of_finite_maximal' (ι := {M : Ideal R | M.IsMaximal}) (fun M => M.val)
    (fun M => M.property) fun x hx => ?_
  refine Submodule.mem_sInf.mpr fun m hm => ?_
  exact hx ⟨m, ⟨hm⟩⟩

/-- Mirror of `T_101013` (`3:96 ∧ 3:81 ∧ 3:88 ⟹ 0:24`): *a right quasi-duo, right Kasch ring with
ACC on principal right ideals is semilocal.* -/
theorem T_101013_right : P_96.right R ∧ P_81.right R ∧ P_88.right R → P_24 R := fun h =>
  (SymmetricRingProperty.symmetric_iff R P_24).2 (T_101013 (R := Rᵐᵒᵖ) h)

end DartLean
