module

public import DartLean.Slop.PI.PIRowenCenter
public import DartLean.Slop.Distributive.DistributiveNoetherianDuo
public import DartLean.Slop.Distributive.DistributiveHelpers


@[expose] public section

universe u

namespace DartLean

/-! # Reduced left distributive PI rings are left Ore

Helpers for `T_100561`.  Everything is left-handed.

* `DistributivePIOre.exists_central_coords_bdd`: Formanek's central coordinates
  (`PIRowen.exists_central_coords`) with the number of coordinates bounded by `d²`, where `d` is
  the degree of a fixed multilinear identity with a coefficient `1` (Kaplansky's bound on the
  primitive factors of `R[X]`).
* `exists_central_relation`: in a PI domain every `x` satisfies `∑ⱼ zⱼ xʲ = 0` with central
  `zⱼ`, not all zero, of degree `≤ d²` (Posner–Kaplansky, in the elementary form of the bounded
  central coordinates plus a vanishing determinant over the centre).
* `exists_pow_normalizes`: in a division ring `Q`, let `V` be a subring whose elements are
  comparable for left divisibility in `V` (a left chain ring).  If `0 ≠ x ∈ V` satisfies a
  nontrivial relation `∑ⱼ aⱼ xʲ = 0` (`j ≤ t`) with central `aⱼ ∈ V`, then `x^k V ⊆ V x^k` for
  some `1 ≤ k ≤ t`.  This is A. A. Tuganbaev, *Semidistributive Modules and Rings* (1998), 9.43
  (two terms of a zero sum in a chain domain are associates) and 9.44 (the normalizing power),
  left-handed.
* `pow_factorial_mul_mem`: the Ore witness `s^N` with `N = (d²)!`: `s^N R ⊆ R s` for every
  regular `s` of a reduced left distributive PI ring.  At each maximal left ideal `M` the kernel
  `H` of `R → A_M` is completely prime (`DistributiveNoetherianDuo.H_prime`), `D = R ⧸ H` is a
  left distributive PI domain, and its local ring `A_M ⊆ Q(D)` is a left chain domain
  (`DistributiveNoetherianDuo.loc_comparable`); the local memberships are glued by
  `DistributiveHelpers.mem_span_singleton_of_forall_isMaximal`.  The exponent `N` does not depend
  on `M`, so no gluing of local witnesses is needed.
-/

namespace DistributivePIOre

open PIRowen P51 CentralPoly Polynomial

/-! ### Bounded central coordinates and central relations -/

section Coords

variable {D : Type u} [Ring D]

/-- **Formanek's central coordinates with a bound.**  As `PIRowen.exists_central_coords`, with
`t ≤ d²` for any multilinear identity of degree `d` with a coefficient `1`. -/
theorem exists_central_coords_bdd [Nontrivial D] (hR : P_11 D) (hpi : P_51 D) {d : ℕ}
    {f : FreeIntAlgebra d} (hf : IsMultilinear f) (h1 : f.coeff (stdWord d) = 1)
    (hid : ∀ r : Fin d → D, evalPI r f = 0) :
    ∃ (t : ℕ) (c : D) (v : Fin t → D) (φ : D → Fin t → D), t ≤ d ^ 2 ∧ c ≠ 0 ∧
      c ∈ Subring.center D ∧ (∀ s i, φ s i ∈ Subring.center D) ∧
      ∀ s, c * s = ∑ i, φ s i * v i := by
  classical
  have hS := P51.P_51_polynomial hpi
  have hJ := PISemiprimeNil.jacobson_polynomial_eq_bot hR hpi
  obtain ⟨t, ⟨v₀, w₀, z₀, -, hne⟩, hcen, hcr⟩ := exists_core hS hJ ⊤ (by simp)
  -- the bound: `razPoly t` is not an identity of `D[X]`, so some primitive factor has dimension
  -- `≥ t`, and Kaplansky bounds that dimension by `d² / 4`
  have ht : t ≤ d ^ 2 := by
    by_contra hlt
    push Not at hlt
    apply hne
    refine eq_zero_of_forall_prim hS hJ fun M hM hs => ?_
    have hidM : ∀ r : Fin d → Prim M, evalPI r f = 0 := fun r => by
      obtain ⟨r', hr'⟩ : ∃ r' : Fin d → D[X], (fun i => prim M (r' i)) = r :=
        ⟨fun i => (prim_surjective M (r i)).choose,
          funext fun i => (prim_surjective M (r i)).choose_spec⟩
      rw [← hr', ← evalPI_map, evalPI_polynomial_eq_zero hf hid, map_zero]
    have h4 := four_mul_cdim_le (P_51_prim hS M) hf h1 hidM
    rw [map_razVal]
    exact razVal_eq_zero_of_cdim_lt (P_51_prim hS M) (by omega) _ _ _
  obtain ⟨v, w, z, hc⟩ : ∃ (v w : Fin t → D) (z : D), razVal v w z ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hne ?_
    rw [← evalPI_razArgs]
    exact evalPI_polynomial_eq_zero (isMultilinear_razPoly t)
      (fun r => by rw [evalPI_razPoly]; exact hcon _ _ _) _
  have hcenR : ∀ v' : Fin t → D, (razVal v' w z) ∈ Subring.center D := fun v' =>
    Subring.mem_center_iff.mpr fun a => C_injective (by
      rw [map_mul, map_mul, map_razVal]
      exact (hcen _ _ _ trivial (C a)).symm)
  have hcrR : ∀ u : Fin (t + 1) → D,
      ∑ i : Fin (t + 1), (-1 : ℤ) ^ (i : ℕ) • (razVal (Fin.removeNth i u) w z * u i) = 0 :=
    fun u => C_injective (by
      have := hcr rfl (fun i => C (w i)) (C z) (fun i => C (u i))
      rw [map_zero, ← this, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, map_mul, map_razVal]
      rfl)
  refine ⟨t, razVal v w z, v, fun s j => (-1 : ℤ) ^ (j : ℕ) •
      razVal (Fin.removeNth j.succ (Fin.cons s v : Fin (t + 1) → D)) w z,
    ht, hc, hcenR v, fun s j => Subring.zsmul_mem _ (hcenR _) _, fun s => ?_⟩
  have h := hcrR (Fin.cons s v)
  rw [Fin.sum_univ_succ] at h
  have h0 : Fin.removeNth 0 (Fin.cons s v : Fin (t + 1) → D) = v := by
    simp [Fin.removeNth_zero]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.cons_zero, Fin.val_succ, Fin.cons_succ,
    h0] at h
  rw [eq_neg_of_add_eq_zero_left h, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_succ, mul_neg_one, neg_smul, neg_neg, smul_mul_assoc]

/-- **Bounded central relations in a PI domain** (Posner–Kaplansky, elementary form): every `x`
satisfies `∑_{j ≤ t} zⱼ xʲ = 0` with central `zⱼ`, not all zero, and `t ≤ d²`. -/
theorem exists_central_relation [IsDomain D] (hpi : P_51 D) {d : ℕ} {f : FreeIntAlgebra d}
    (hf : IsMultilinear f) (h1 : f.coeff (stdWord d) = 1) (hid : ∀ r : Fin d → D, evalPI r f = 0)
    (x : D) :
    ∃ t ≤ d ^ 2, ∃ z : Fin (t + 1) → D, (∀ j, z j ∈ Subring.center D) ∧ (∃ j, z j ≠ 0) ∧
      ∑ j : Fin (t + 1), z j * x ^ (j : ℕ) = 0 := by
  classical
  have hR : P_11 D := fun a ha => by
    have := ha 1
    rw [mul_one] at this
    exact mul_self_eq_zero.mp this
  obtain ⟨t, c, v, φ, ht, hc0, hcZ, hφZ, hcs⟩ := exists_central_coords_bdd hR hpi hf h1 hid
  let A : Matrix (Fin (t + 1)) (Fin (t + 1)) (Subring.center D) := fun i j =>
    if h : (i : ℕ) < t then ⟨φ (x ^ (j : ℕ)) ⟨i, h⟩, hφZ _ _⟩ else 0
  have hdet : A.det = 0 := Matrix.det_eq_zero_of_row_eq_zero (Fin.last t) fun j => by simp [A]
  obtain ⟨z, hz0, hAz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨t, ht, fun j => (z j : D), fun j => (z j).property, ?_, ?_⟩
  · by_contra h
    push Not at h
    exact hz0 (funext fun j => Subtype.ext (h j))
  · have hrow : ∀ i : Fin t, ∑ j : Fin (t + 1), φ (x ^ (j : ℕ)) i * (z j : D) = 0 := by
      intro i
      have := congrArg (fun q : Subring.center D => (q : D)) (congrFun hAz ⟨i, by omega⟩)
      simpa [Matrix.mulVec, dotProduct, A, i.isLt] using this
    have hzc : ∀ j (q : D), (z j : D) * q = q * (z j : D) := fun j q =>
      (Subring.mem_center_iff.mp (z j).property q).symm
    have key : c * ∑ j : Fin (t + 1), (z j : D) * x ^ (j : ℕ) = 0 := by
      calc c * ∑ j : Fin (t + 1), (z j : D) * x ^ (j : ℕ)
          = ∑ j : Fin (t + 1), (z j : D) * (c * x ^ (j : ℕ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← mul_assoc, ← mul_assoc, Subring.mem_center_iff.mp hcZ]
        _ = ∑ j : Fin (t + 1), ∑ i, φ (x ^ (j : ℕ)) i * (z j : D) * v i := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hcs, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← mul_assoc, hzc]
        _ = ∑ i, (∑ j : Fin (t + 1), φ (x ^ (j : ℕ)) i * (z j : D)) * v i := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]
        _ = 0 := by simp [hrow]
    exact (mul_eq_zero.mp key).resolve_left hc0

end Coords

/-! ### Normalizing powers in a left chain subring of a division ring -/

section Chain

variable {Q : Type*} [DivisionRing Q] (V : Subring Q)
  (hV : ∀ X ∈ V, ∀ Y ∈ V, (∃ c ∈ V, Y = c * X) ∨ (∃ c ∈ V, X = c * Y))
include hV

/-- In a left chain subring, the elements that are not units of `V` are closed under addition. -/
theorem nonunit_add {p q : Q} (hp : p ∈ V ∧ (p ≠ 0 → p⁻¹ ∉ V)) (hq : q ∈ V ∧ (q ≠ 0 → q⁻¹ ∉ V)) :
    p + q ∈ V ∧ (p + q ≠ 0 → (p + q)⁻¹ ∉ V) := by
  refine ⟨V.add_mem hp.1 hq.1, fun hw hwV => ?_⟩
  -- if `q = c p` then `p⁻¹ = (p + q)⁻¹ (1 + c)`, and symmetrically
  have key : ∀ {p q : Q}, (p ∈ V ∧ (p ≠ 0 → p⁻¹ ∉ V)) → p + q ≠ 0 → (p + q)⁻¹ ∈ V →
      ∀ c ∈ V, q = c * p → False := by
    intro p q hp hw hwV c hc hqc
    have hpq : p + q = (1 + c) * p := by rw [hqc]; noncomm_ring
    have hp0 : p ≠ 0 := by rintro rfl; exact hw (by rw [hpq, mul_zero])
    apply hp.2 hp0
    have : p⁻¹ = (p + q)⁻¹ * (1 + c) := by
      rw [hpq, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (by
        intro h; exact hw (by rw [hpq, h, zero_mul])), mul_one]
    rw [this]
    exact V.mul_mem hwV (V.add_mem V.one_mem hc)
  rcases hV p hp.1 q hq.1 with ⟨c, hc, hqc⟩ | ⟨c, hc, hpc⟩
  · exact key hp hw hwV c hc hqc
  · rw [add_comm] at hw hwV
    exact key hq hw hwV c hc hpc

omit hV in
/-- A finite nonempty family in a left chain subring has a member dividing all others on the
left. -/
theorem exists_top (hV : ∀ X ∈ V, ∀ Y ∈ V, (∃ c ∈ V, Y = c * X) ∨ (∃ c ∈ V, X = c * Y))
    {ι : Type*} (d : ι → Q) (hd : ∀ i, d i ∈ V) {s : Finset ι} (hs : s.Nonempty) :
    ∃ i₀ ∈ s, ∀ i ∈ s, ∃ b ∈ V, d i = b * d i₀ := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, by simp, fun i hi => ⟨1, V.one_mem, by simp at hi; simp [hi]⟩⟩
  | cons a s ha hs ih =>
    obtain ⟨i₀, hi₀, htop⟩ := ih
    rcases hV (d i₀) (hd i₀) (d a) (hd a) with ⟨c, hc, hac⟩ | ⟨c, hc, hca⟩
    · refine ⟨i₀, Finset.mem_cons.mpr (Or.inr hi₀), fun i hi => ?_⟩
      rcases Finset.mem_cons.mp hi with rfl | hi
      · exact ⟨c, hc, hac⟩
      · exact htop i hi
    · refine ⟨a, Finset.mem_cons_self a s, fun i hi => ?_⟩
      rcases Finset.mem_cons.mp hi with rfl | hi
      · exact ⟨1, V.one_mem, (one_mul _).symm⟩
      · obtain ⟨b, hb, hib⟩ := htop i hi
        exact ⟨b * c, V.mul_mem hb hc, by rw [hib, hca, mul_assoc]⟩

/-- **Tuganbaev 9.43–9.44, left-handed.**  If `0 ≠ x ∈ V` satisfies `∑_{j ≤ t} aⱼ xʲ = 0` with
central `aⱼ ∈ V`, not all zero, then `x^k V ⊆ V x^k` for some `1 ≤ k ≤ t`. -/
theorem exists_pow_normalizes {t : ℕ} (a : Fin (t + 1) → Q) (ha : ∀ j q, a j * q = q * a j)
    (haV : ∀ j, a j ∈ V) (hne : ∃ j, a j ≠ 0) {x : Q} (hxV : x ∈ V) (hx : x ≠ 0)
    (hsum : ∑ j, a j * x ^ (j : ℕ) = 0) :
    ∃ k, 1 ≤ k ∧ k ≤ t ∧ ∀ v ∈ V, ∃ v' ∈ V, x ^ k * v = v' * x ^ k := by
  classical
  set d : Fin (t + 1) → Q := fun j => a j * x ^ (j : ℕ) with hd
  have hdV : ∀ j, d j ∈ V := fun j => V.mul_mem (haV j) (V.pow_mem hxV _)
  have hd0 : ∀ j, d j = 0 ↔ a j = 0 := fun j => by
    simp [hd, mul_eq_zero, pow_ne_zero _ hx]
  set T := Finset.univ.filter fun j => a j ≠ 0
  obtain ⟨j₁, hj₁⟩ := hne
  obtain ⟨i₀, hi₀T, htop⟩ := exists_top V hV d hdV (s := T) ⟨j₁, by simp [T, hj₁]⟩
  have hi₀ : d i₀ ≠ 0 := fun h => (Finset.mem_filter.mp hi₀T).2 ((hd0 i₀).mp h)
  set b : Fin (t + 1) → Q := fun i => d i * (d i₀)⁻¹ with hb
  have hbd : ∀ i, d i = b i * d i₀ := fun i => by
    rw [hb, mul_assoc, inv_mul_cancel₀ hi₀, mul_one]
  have hbV : ∀ i, b i ∈ V := by
    intro i
    by_cases hi : a i = 0
    · rw [hb]; simp only; rw [(hd0 i).mpr hi, zero_mul]; exact V.zero_mem
    · obtain ⟨c, hc, hic⟩ := htop i (by simp [T, hi])
      rw [hb]; simp only; rw [hic, mul_assoc, mul_inv_cancel₀ hi₀, mul_one]; exact hc
  have hb1 : b i₀ = 1 := mul_inv_cancel₀ hi₀
  have hbsum : ∑ i, b i = 0 := by
    rw [hb]; simp only; rw [← Finset.sum_mul]; rw [show ∑ i, d i = 0 from hsum, zero_mul]
  have hrest : ∑ i ∈ Finset.univ.erase i₀, b i = -1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hb1] at hbsum
    exact eq_neg_of_add_eq_zero_right hbsum
  -- some `b j`, `j ≠ i₀`, is a unit of `V`
  obtain ⟨j, hj, hj0, hjV⟩ : ∃ j ∈ Finset.univ.erase i₀, b j ≠ 0 ∧ (b j)⁻¹ ∈ V := by
    by_contra hcon
    push Not at hcon
    have hP : (∑ i ∈ Finset.univ.erase i₀, b i) ∈ V ∧
        ((∑ i ∈ Finset.univ.erase i₀, b i) ≠ 0 → (∑ i ∈ Finset.univ.erase i₀, b i)⁻¹ ∉ V) :=
      Finset.sum_induction _ (fun q => q ∈ V ∧ (q ≠ 0 → q⁻¹ ∉ V))
        (fun p q hp hq => nonunit_add V hV hp hq) ⟨V.zero_mem, fun h => absurd rfl h⟩
        (fun i hi => ⟨hbV i, hcon i hi⟩)
    rw [hrest] at hP
    exact hP.2 (neg_ne_zero.mpr one_ne_zero) (by rw [inv_neg, inv_one]; exact V.neg_mem V.one_mem)
  have hji : j ≠ i₀ := Finset.ne_of_mem_erase hj
  -- the normalizing power from an associate pair `a_lo x^lo = u a_hi x^hi`, `lo < hi`
  have pair : ∀ lo hi : Fin (t + 1), lo < hi → ∀ u : Q, u ∈ V → u⁻¹ ∈ V → u ≠ 0 →
      a hi ≠ 0 → d lo = u * d hi →
      ∃ k, 1 ≤ k ∧ k ≤ t ∧ ∀ v ∈ V, ∃ v' ∈ V, x ^ k * v = v' * x ^ k := by
    intro lo hi hlt u hu hu' hu0 hhi hrel
    refine ⟨(hi : ℕ) - lo, by omega, by omega, fun v hv => ⟨u⁻¹ * v * u,
      V.mul_mem (V.mul_mem hu' hv) hu, ?_⟩⟩
    set k := (hi : ℕ) - lo
    have hx' : x ^ (lo : ℕ) ≠ 0 := pow_ne_zero _ hx
    -- `a_lo = u a_hi x^k`
    have hlo : a lo = u * a hi * x ^ k := by
      have : a lo * x ^ (lo : ℕ) = u * a hi * x ^ k * x ^ (lo : ℕ) := by
        have e : (hi : ℕ) = k + lo := by omega
        rw [show a lo * x ^ (lo : ℕ) = d lo from rfl, hrel, hd]
        simp only
        rw [e, pow_add]; noncomm_ring
      exact mul_right_cancel₀ hx' this
    have huah : u * a hi ≠ 0 := mul_ne_zero hu0 hhi
    apply mul_left_cancel₀ huah
    have h1 : u * a hi * (x ^ k * v) = v * (u * a hi * x ^ k) := by
      rw [← mul_assoc, ← hlo, ha lo v]
    rw [h1]
    calc v * (u * a hi * x ^ k) = (u * u⁻¹) * v * u * a hi * x ^ k := by
          rw [mul_inv_cancel₀ hu0]; noncomm_ring
      _ = u * (u⁻¹ * v * u) * a hi * x ^ k := by noncomm_ring
      _ = u * a hi * (u⁻¹ * v * u * x ^ k) := by
          rw [mul_assoc u (u⁻¹ * v * u) (a hi), ← ha hi]; noncomm_ring
  rcases lt_or_gt_of_ne hji with hlt | hlt
  · exact pair j i₀ hlt (b j) (hbV j) hjV hj0 (fun h => hi₀ ((hd0 i₀).mpr h)) (hbd j)
  · refine pair i₀ j hlt (b j)⁻¹ hjV (by rw [inv_inv]; exact hbV j) (inv_ne_zero hj0) ?_ ?_
    · intro h
      exact hj0 (by rw [hb]; simp only; rw [(hd0 j).mpr h, zero_mul])
    · rw [hbd j, ← mul_assoc, inv_mul_cancel₀ hj0, one_mul]

omit hV in
/-- Normalizing powers are closed under multiples of the exponent. -/
theorem pow_mul_normalizes {x : Q} {k : ℕ} (hk : ∀ v ∈ V, ∃ v' ∈ V, x ^ k * v = v' * x ^ k)
    (m : ℕ) : ∀ v ∈ V, ∃ v' ∈ V, x ^ (k * m) * v = v' * x ^ (k * m) := by
  induction m with
  | zero => exact fun v hv => ⟨v, hv, by simp⟩
  | succ m ih =>
    intro v hv
    obtain ⟨v₁, hv₁, h₁⟩ := hk v hv
    obtain ⟨v₂, hv₂, h₂⟩ := ih v₁ hv₁
    refine ⟨v₂, hv₂, ?_⟩
    rw [Nat.mul_succ, pow_add, mul_assoc, h₁, ← mul_assoc, h₂, mul_assoc]

end Chain

/-! ### The Ore witness `s^N` -/

section Main

open DistributiveNoetherianDuo OreLocalization nonZeroDivisors

variable {R : Type u} [Ring R]

/-- In the left fractions of a left Ore domain, the image of a central element is central. -/
theorem ι_central {D : Type u} [Ring D] [IsDomain D] [OreSet D⁰] {z : D}
    (hz : z ∈ Subring.center D) (q : Qt D) : ι z * q = q * ι z := by
  obtain ⟨s, x, hs, hsq⟩ := exists_mul_eq q
  have hs' : (ι s : Qt D) ≠ 0 := ι_ne_zero hs
  have hq : q = (ι s)⁻¹ * ι x := by rw [← hsq, ← mul_assoc, inv_mul_cancel₀ hs', one_mul]
  have hzs : Commute (ι z) (ι s : Qt D) := by
    change ι z * ι s = ι s * ι z
    rw [← map_mul, ← map_mul, Subring.mem_center_iff.mp hz s]
  have hzx : ι z * ι x = ι x * ι z := by
    rw [← map_mul, ← map_mul, Subring.mem_center_iff.mp hz x]
  rw [hq, ← mul_assoc, hzs.inv_right₀.eq, mul_assoc, hzx, mul_assoc]

/-- **The local step.**  For a maximal left ideal `M` of a reduced left distributive ring with a
multilinear identity `f` of degree `d` and coefficient `1`, and a regular `s`, some `g ∉ M` has
`g s^N r ∈ R s`, where `N = (d²)!`. -/
theorem exists_mul_pow_mem [IsReduced R] (hd : P_104.left R) (hpi : P_51 R) {d : ℕ}
    {f : FreeIntAlgebra d} (hf : IsMultilinear f) (h1 : f.coeff (stdWord d) = 1)
    (hid : ∀ r : Fin d → R, evalPI r f = 0) {s : R} (hs : s ∈ R⁰) (r : R) {M : Ideal R}
    (hM : M.IsMaximal) : ∃ g ∉ M, ∃ r' : R, g * (s ^ (d ^ 2).factorial * r) = r' * s := by
  classical
  have hG : Good M := good_of_distrib hd hM
  set I := H hG with hI
  set π : R →+* R ⧸ I := Ideal.Quotient.mk I with hπ
  have hπs : Function.Surjective π := Ideal.Quotient.mk_surjective
  have : IsDomain (R ⧸ I) := isDomain_quot hd hG
  have hdD : P_104.left (R ⧸ I) := distrib_quot hd I
  have : OreSet (R ⧸ I)⁰ := (nonempty_oreSet_of_distrib hdD).some
  -- the image of `M`
  set M' : Ideal (R ⧸ I) := M.map π with hM'
  have hmem : ∀ y : R, π y ∈ M' ↔ y ∈ M := by
    intro y
    refine ⟨fun h => ?_, fun h => Ideal.mem_map_of_mem π h⟩
    obtain ⟨x, hxM, hxy⟩ := (Ideal.mem_map_iff_of_surjective π hπs).mp h
    have hxyI : x - y ∈ I := by
      rw [← Ideal.Quotient.eq]; exact hxy
    have := M.sub_mem hxM (H_le hG hxyI)
    rwa [sub_sub_cancel] at this
  have hG' : Good M' := by
    refine ⟨fun h => hG.one ((hmem 1).mp (by rw [map_one]; exact h)), fun {x y} hx hy => ?_,
      fun p q hq => ?_⟩
    · obtain ⟨x, rfl⟩ := hπs x
      obtain ⟨y, rfl⟩ := hπs y
      rw [← map_mul, hmem]
      exact hG.mul (fun h => hx ((hmem x).mpr h)) (fun h => hy ((hmem y).mpr h))
    · obtain ⟨p, rfl⟩ := hπs p
      obtain ⟨q, rfl⟩ := hπs q
      obtain ⟨u, v, hu, huv⟩ := hG.ore p q (fun h => hq ((hmem q).mpr h))
      exact ⟨π u, π v, fun h => hu ((hmem u).mp h), by rw [← map_mul, ← map_mul, huv]⟩
  set V := loc hG' with hV
  have hVc := fun X (hX : X ∈ V) Y (hY : Y ∈ V) => loc_comparable hdD hG' hX hY
  -- the bounded central relation for `π s`
  have h51D : P_51 (R ⧸ I) := P51.P_51_of_surjective π hπs hpi
  have hidD : ∀ r : Fin d → R ⧸ I, evalPI r f = 0 := fun r => by
    obtain ⟨r', hr'⟩ : ∃ r' : Fin d → R, (fun i => π (r' i)) = r :=
      ⟨fun i => (hπs (r i)).choose, funext fun i => (hπs (r i)).choose_spec⟩
    rw [← hr', ← evalPI_map, hid, map_zero]
  obtain ⟨t, ht, z, hzc, ⟨j₀, hj₀⟩, hzs⟩ := exists_central_relation h51D hf h1 hidD (π s)
  have hsI : π s ≠ 0 := by
    intro h
    obtain ⟨u, hu, hus⟩ := (mem_H hG).mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have : u = 0 := (mem_nonZeroDivisors_iff.mp hs).2 u hus
    exact hu (this ▸ M.zero_mem)
  obtain ⟨k, hk1, hkt, hk⟩ := exists_pow_normalizes V hVc (fun j => ι (z j))
    (fun j q => ι_central (hzc j) q) (fun j => ι_mem_loc hG' _) ⟨j₀, ι_ne_zero hj₀⟩
    (ι_mem_loc hG' (π s)) (ι_ne_zero hsI)
    (by rw [← map_zero (ι : R ⧸ I →+* Qt (R ⧸ I)), ← hzs, map_sum]; simp [map_mul, map_pow])
  -- `x^N V ⊆ V x^N`
  set N := (d ^ 2).factorial
  obtain ⟨m, hm⟩ : k ∣ N := Nat.dvd_factorial hk1 (ht.trans' hkt)
  obtain ⟨v', hv', hNv⟩ := pow_mul_normalizes V hk m (ι (π r)) (ι_mem_loc hG' _)
  rw [← hm] at hNv
  obtain ⟨g', y', hg', hgy⟩ := (mem_loc hG').mp hv'
  obtain ⟨g, rfl⟩ := hπs g'
  obtain ⟨y, rfl⟩ := hπs y'
  have hN : N = (N - 1) + 1 := (Nat.succ_pred_eq_of_pos (Nat.factorial_pos _)).symm
  -- in `Q(D)`: `ι(g s^N r) = ι(y s^(N-1) s)`
  have hQ : (ι (π (g * (s ^ N * r))) : Qt (R ⧸ I)) = ι (π (y * s ^ (N - 1) * s)) := by
    simp only [map_mul, map_pow]
    calc ι (π g) * (ι (π s) ^ N * ι (π r)) = ι (π g) * v' * ι (π s) ^ N := by
          rw [hNv, mul_assoc]
      _ = ι (π y) * ι (π s) ^ (N - 1) * ι (π s) := by
          rw [hgy, mul_assoc, ← pow_succ, ← hN]
  have hD := ι_injective hQ
  rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem] at hD
  obtain ⟨w, hw, hw0⟩ := (mem_H hG).mp hD
  refine ⟨w * g, hG.mul hw (fun h => hg' ((hmem g).mpr h)), w * y * s ^ (N - 1), ?_⟩
  rw [mul_sub, sub_eq_zero] at hw0
  rw [mul_assoc, hw0]; noncomm_ring

/-- **Reduced ∧ left distributive ∧ PI ⟹ `s^N R ⊆ R s`**, `N = (d²)!`, for every regular `s`. -/
theorem pow_factorial_mul_mem [IsReduced R] (hd : P_104.left R) (hpi : P_51 R) {d : ℕ}
    {f : FreeIntAlgebra d} (hf : IsMultilinear f) (h1 : f.coeff (stdWord d) = 1)
    (hid : ∀ r : Fin d → R, evalPI r f = 0) {s : R} (hs : s ∈ R⁰) (r : R) :
    ∃ r' : R, s ^ (d ^ 2).factorial * r = r' * s := by
  obtain ⟨r', hr'⟩ := Ideal.mem_span_singleton'.mp
    (DistributiveHelpers.mem_span_singleton_of_forall_isMaximal fun M hM =>
      exists_mul_pow_mem hd hpi hf h1 hid hs r hM)
  exact ⟨r', hr'.symm⟩

/-- **Reduced ∧ left distributive ∧ PI ⟹ left Ore.** -/
theorem P_94_left (hd : P_104.left R) (hpi : P_51 R) (h10 : P_10 R) : P_94.left R := by
  have : IsReduced R := h10
  obtain ⟨d, f, hf, h1, hid⟩ := exists_multilinear hpi
  refine SerialOre.P_94_left_of_forall_exists fun r s hs => ?_
  obtain ⟨r', hr'⟩ := pow_factorial_mul_mem hd hpi hf h1 hid hs r
  exact ⟨s ^ (d ^ 2).factorial, pow_mem hs _, r', hr'⟩

end Main

end DistributivePIOre

end DartLean
