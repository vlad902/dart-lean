module

public import DartLean.Slop.Regular.GoodearlBergmanRegular

@[expose] public section

namespace DartLean

universe u

/-! # An involution on Goodearl–Bergman's `R = R₁ ∩ R₂` (DaRT's `RING_000082`)

The residue pairing `⟨f, g⟩ = res(f g)` (the coefficient of `t⁻¹` in `f g`) on `K = F((t))` is
symmetric and nondegenerate (`⟨t^{-1-k}, h⟩ = h_k`).  For `x ∈ R₂` (`x = a` on `tⁿT`,
`(x - a)K ⊆ t⁻ⁿT`) the adjoint
`(x* g)_k = ⟨x t^{-1-k}, g⟩`
is a Laurent series (for `k ≤ -1-n` it is `(a g)_k`), and `⟨x f, g⟩ = ⟨f, x* g⟩` (`adj_pair`):
split `f` into a finite part `Σ_{i ≤ U} fᵢ tⁱ`, on which `x` is linear, and a tail in `t^{U+1}T` on
which `x = a`; `a`'s contribution is symmetric and vanishes on the tail for `U ≫ 0`.

Consequently `x ↦ x*` is additive, reverses products, and is involutive; it preserves `R₂`
(`x* = a` on `tⁿT`, `(x* - a)K ⊆ t⁻ⁿT`) and `R₁` (`T⊥ = T`, `V⊥ = V`).  This is the involution of
the ring `R_82`. -/

namespace GoodearlBergman

variable {F : Type u} [Field F]

/-- The residue pairing `⟨f, g⟩ = res (f g)`. -/
noncomputable def pair (f g : K F) : F := (f * g).coeff (-1)

theorem pair_comm (f g : K F) : pair f g = pair g f := by rw [pair, pair, mul_comm]

theorem pair_add_left (f f' g : K F) : pair (f + f') g = pair f g + pair f' g := by
  rw [pair, pair, pair, add_mul, HahnSeries.coeff_add]

theorem pair_add_right (f g g' : K F) : pair f (g + g') = pair f g + pair f g' := by
  rw [pair_comm, pair_add_left, pair_comm g, pair_comm g']

theorem pair_sub_left (f f' g : K F) : pair (f - f') g = pair f g - pair f' g := by
  rw [pair, pair, pair, sub_mul, HahnSeries.coeff_sub]

theorem smul_eq_single_mul (c : F) (f : K F) : c • f = HahnSeries.single 0 c * f :=
  (HahnSeries.single_zero_mul_eq_smul).symm

theorem pair_smul_left (c : F) (f g : K F) : pair (c • f) g = c * pair f g := by
  rw [pair, pair, smul_eq_single_mul, mul_assoc]
  have := HahnSeries.coeff_single_mul_add (r := c) (x := f * g) (a := (-1 : ℤ)) (b := 0)
  rwa [add_zero] at this

theorem pair_smul_right (c : F) (f g : K F) : pair f (c • g) = c * pair f g := by
  rw [pair_comm, pair_smul_left, pair_comm]

theorem pair_sum_left {ι : Type*} (s : Finset ι) (f : ι → K F) (g : K F) :
    pair (∑ i ∈ s, f i) g = ∑ i ∈ s, pair (f i) g := by
  rw [pair, Finset.sum_mul, HahnSeries.coeff_sum]; rfl

theorem pair_single_left (i : ℤ) (c : F) (g : K F) :
    pair (HahnSeries.single i c) g = c * g.coeff (-1 - i) := by
  rw [pair]
  have := HahnSeries.coeff_single_mul_add (r := c) (x := g) (a := -1 - i) (b := i)
  rwa [show -1 - i + i = -1 by ring] at this

/-- Nondegeneracy: `⟨t^{-1-k}, h⟩ = h_k`. -/
theorem pair_single_one (k : ℤ) (h : K F) : pair (HahnSeries.single (-1 - k) 1) h = h.coeff k := by
  rw [pair_single_left, one_mul, show -1 - (-1 - k) = k by ring]

theorem pair_mul_left (a f g : K F) : pair (a * f) g = pair f (a * g) := by
  rw [pair, pair, mul_comm a f, mul_assoc]

theorem pair_eq_zero_of_mem {f g : K F} {d e : ℤ} (hf : f ∈ Tge F d) (hg : g ∈ Tge F e)
    (h : 0 ≤ d + e) : pair f g = 0 :=
  mul_mem_Tge hf hg (-1) (by omega)

theorem trunc_eq_sum {f : K F} {d : ℤ} (hf : f ∈ Tge F d) (c : ℤ) :
    trunc F c f = ∑ i ∈ Finset.Ico d c, HahnSeries.single i (f.coeff i) := by
  refine HahnSeries.coeff_inj.mp (funext fun j => ?_)
  rw [trunc_coeff, HahnSeries.coeff_sum]
  by_cases hj : j ∈ Finset.Ico d c
  · rw [Finset.sum_eq_single j (fun i _ hij => HahnSeries.coeff_single_of_ne (Ne.symm hij))
      (fun h => absurd hj h), HahnSeries.coeff_single_same, ite_eq_left (Finset.mem_Ico.mp hj).2]
  · rw [Finset.sum_eq_zero (fun i hi => HahnSeries.coeff_single_of_ne (by
      rintro rfl; exact hj hi))]
    by_cases hjc : j < c
    · rw [ite_eq_left hjc]
      exact hf j (by rw [Finset.mem_Ico] at hj; omega)
    · rw [ite_eq_right hjc]

/-- **The pairing as a finite sum.** -/
theorem pair_eq_sum {f g : K F} {d e U : ℤ} (hf : f ∈ Tge F d) (hg : g ∈ Tge F e)
    (hU : 0 ≤ U + 1 + e) :
    pair f g = ∑ i ∈ Finset.Ico d (U + 1), f.coeff i * g.coeff (-1 - i) := by
  have hsplit : f = trunc F (U + 1) f + (f - trunc F (U + 1) f) := by abel
  conv_lhs => rw [hsplit]
  rw [pair_add_left, pair_eq_zero_of_mem (sub_trunc_mem_Tge (U + 1) f) hg hU, add_zero,
    trunc_eq_sum hf, pair_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pair_single_left]

theorem pair_V_V {f g : K F} (hf : f ∈ V F) (hg : g ∈ V F) : pair f g = 0 := by
  obtain ⟨d, hd⟩ := exists_mem_Tge f
  obtain ⟨e, he⟩ := exists_mem_Tge g
  rw [pair_eq_sum hd he (U := max 0 (-1 - e)) (by omega)]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : 0 ≤ i
  · rw [(mem_V_iff.mp hf) i hi, zero_mul]
  · rw [(mem_V_iff.mp hg) (-1 - i) (by omega), mul_zero]

/-! ### The adjoint -/

/-- `(x* g)_k = ⟨x t^{-1-k}, g⟩`. -/
noncomputable def adjCoeff (x : E F) (g : K F) (k : ℤ) : F := pair (x (HahnSeries.single (-1 - k) 1)) g

theorem adjCoeff_of_le {x : E F} {a : K F} {n : ℤ} (hx : IsR2At x a n) (g : K F) {k : ℤ}
    (hk : k ≤ -1 - n) : adjCoeff x g k = (a * g).coeff k := by
  rw [adjCoeff, hx.2.1 _ (Tge_antitone (by omega) (single_mem_Tge _)), pair_mul_left,
    pair_single_one]

theorem bddBelow_adjCoeff {x : E F} (hx : IsR2 x) (g : K F) :
    BddBelow (Function.support (adjCoeff x g)) := by
  obtain ⟨a, n, hxa⟩ := hx
  obtain ⟨m, hm⟩ := exists_mem_Tge (a * g)
  refine ⟨min m (-n), fun k hk => ?_⟩
  by_contra hlt
  push Not at hlt
  exact hk (by rw [adjCoeff_of_le hxa g (by omega), hm k (by omega)])

/-- The adjoint of `x ∈ R₂` for the residue pairing. -/
noncomputable def adj (x : E F) (hx : IsR2 x) : E F where
  toFun g := HahnSeries.ofSuppBddBelow (adjCoeff x g) (bddBelow_adjCoeff hx g)
  map_add' g g' := by
    refine HahnSeries.coeff_inj.mp (funext fun k => ?_)
    simp only [HahnSeries.coeff_ofSuppBddBelow, HahnSeries.coeff_add, adjCoeff, pair_add_right]
  map_smul' c g := by
    refine HahnSeries.coeff_inj.mp (funext fun k => ?_)
    simp only [HahnSeries.coeff_ofSuppBddBelow, HahnSeries.coeff_smul, adjCoeff, pair_smul_right,
      RingHom.id_apply, smul_eq_mul]

theorem adj_coeff {x : E F} (hx : IsR2 x) (g : K F) (k : ℤ) :
    (adj x hx g).coeff k = pair (x (HahnSeries.single (-1 - k) 1)) g := rfl

/-- **The adjunction formula** `⟨x f, g⟩ = ⟨f, x* g⟩`. -/
theorem adj_pair {x : E F} (hx : IsR2 x) (f g : K F) : pair (x f) g = pair f (adj x hx g) := by
  obtain ⟨a, n, hxa⟩ := id hx
  obtain ⟨d, hd⟩ := exists_mem_Tge f
  obtain ⟨e, he⟩ := exists_mem_Tge (adj x hx g)
  obtain ⟨m, hm⟩ := exists_mem_Tge (a * g)
  set U := max n (max (-1 - e) (-1 - m)) with hU
  -- right-hand side
  rw [pair_eq_sum hd he (U := U) (by omega)]
  simp only [adj_coeff, show ∀ i : ℤ, -1 - (-1 - i) = i from fun i => by ring]
  -- left-hand side
  have hsplit : f = trunc F (U + 1) f + (f - trunc F (U + 1) f) := by abel
  have htail : f - trunc F (U + 1) f ∈ Tge F (U + 1) := sub_trunc_mem_Tge (U + 1) f
  conv_lhs => rw [hsplit]
  rw [map_add, hxa.2.1 _ (Tge_antitone (by omega) htail), pair_add_left,
    pair_mul_left, pair_comm _ (a * g), pair_eq_zero_of_mem hm htail (by omega), add_zero,
    trunc_eq_sum hd, map_sum, pair_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [single_eq_coeff_smul_single_one, map_smul, pair_smul_left]

theorem adj_isR2At {x : E F} {a : K F} {n : ℤ} (hx : IsR2 x) (hxa : IsR2At x a n) :
    IsR2At (adj x hx) a n := by
  refine ⟨hxa.1, fun g hg => ?_, fun g => ?_⟩
  · refine HahnSeries.coeff_inj.mp (funext fun k => ?_)
    change adjCoeff x g k = (a * g).coeff k
    by_cases hk : k ≤ -1 - n
    · exact adjCoeff_of_le hxa g hk
    · have hs : x (HahnSeries.single (-1 - k) 1) = a * HahnSeries.single (-1 - k) 1 +
          (x (HahnSeries.single (-1 - k) 1) - a * HahnSeries.single (-1 - k) 1) := by abel
      rw [adjCoeff, hs, pair_add_left, pair_eq_zero_of_mem (hxa.2.2 _) hg (by omega), add_zero,
        pair_mul_left, pair_single_one]
  · intro k hk
    rw [HahnSeries.coeff_sub]
    change adjCoeff x g k - (a * g).coeff k = 0
    rw [adjCoeff_of_le hxa g (by omega), sub_self]

theorem adj_isR2 {x : E F} (hx : IsR2 x) : IsR2 (adj x hx) := by
  obtain ⟨a, n, hxa⟩ := id hx
  exact ⟨a, n, adj_isR2At hx hxa⟩

theorem adj_mem_R1 {x : E F} (hx1 : x ∈ R1 F) (hx : IsR2 x) : adj x hx ∈ R1 F := by
  refine ⟨fun g hg => mem_V_iff.mpr fun k hk => ?_, fun g hg k hk => ?_⟩
  · rw [adj_coeff]
    refine pair_V_V (hx1.1 _ ?_) hg
    rw [mem_V_iff]
    intro i hi
    rw [HahnSeries.coeff_single_of_ne (by omega)]
  · rw [adj_coeff]
    refine pair_eq_zero_of_mem (hx1.2 _ ?_) hg (by norm_num)
    intro i hi
    rw [HahnSeries.coeff_single_of_ne (by omega)]

theorem adj_adj {x : E F} (hx : IsR2 x) : adj (adj x hx) (adj_isR2 hx) = x := by
  refine LinearMap.ext fun g => HahnSeries.coeff_inj.mp (funext fun k => ?_)
  rw [adj_coeff, pair_comm, ← adj_pair, pair_comm, pair_single_one]

theorem adj_mul {x y : E F} (hx : IsR2 x) (hy : IsR2 y) (hxy : IsR2 (x * y)) :
    adj (x * y) hxy = adj y hy * adj x hx := by
  refine LinearMap.ext fun g => HahnSeries.coeff_inj.mp (funext fun k => ?_)
  rw [adj_coeff, mul_apply_eq_comp, adj_pair hx, adj_pair hy, pair_single_one]
  rfl

theorem adj_add {x y : E F} (hx : IsR2 x) (hy : IsR2 y) (hxy : IsR2 (x + y)) :
    adj (x + y) hxy = adj x hx + adj y hy := by
  refine LinearMap.ext fun g => HahnSeries.coeff_inj.mp (funext fun k => ?_)
  rw [adj_coeff, LinearMap.add_apply, pair_add_left, LinearMap.add_apply, HahnSeries.coeff_add,
    adj_coeff, adj_coeff]

/-- **The residue-adjoint involution on `R = R₁ ∩ R₂`.** -/
@[instance_reducible]
noncomputable def starRingRsub : StarRing (Rsub F) where
  star x := ⟨adj x.val x.property.2, adj_mem_R1 x.property.1 x.property.2, adj_isR2 x.property.2⟩
  star_involutive x := Subtype.ext (adj_adj x.property.2)
  star_mul x y := Subtype.ext (adj_mul x.property.2 y.property.2 (x * y).property.2)
  star_add x y := Subtype.ext (adj_add x.property.2 y.property.2 (x + y).property.2)

end GoodearlBergman

end DartLean
