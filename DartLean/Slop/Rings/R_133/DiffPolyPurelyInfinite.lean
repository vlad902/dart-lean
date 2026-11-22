module

public import DartLean.Slop.OreExtension.DiffPolyLift
public import DartLean.Slop.OreExtension.DifferentialPolynomialSimple
public import DartLean.Slop.Rings.R_133.CoeffDerivation
public import DartLean.Slop.Rings.R_133.Involution
public import DartLean.Slop.RingProperties.P_48.Def

@[expose] public section

namespace DartLean

universe u

/-! # `R_133[y; d]` with a coefficientwise derivation is purely infinite

Let `k = R_133 prm = K₀[M]` (the polycyclic algebra on an infinite alphabet over the field `K`), let
`δ` be a non-inner derivation of `K` (characteristic `0`), and let `D` be its coefficientwise
extension to `k` (`R_133.coeffDeriv`).  Then **every nonzero `a ∈ R = k[y; D]` has `s a t = 1`**:

1. With `a_N` the top coefficient of `a`, `l a_N r = c ∈ K*` (`R_133.exists_mul_mul_eq_algebraMap`),
   so `F = c⁻¹ l a r` has top coefficient `1`.
2. A letter `z` fresh for every coefficient of `F` compresses: `z* F z` lies in the image `ι(A)` of
   `A = K[y; δ]`, with top coefficient `1` (`R_133.exists_gS_mul_mul_gE_eq_algebraMap`; the letters
   commute with `y` because `D` kills them).
3. `A` is simple (Amitsur, `DiffPoly.isSimpleRing_of_not_inner`), so `∑ uᵢ g vᵢ = 1` in `A`; with
   distinct letters `zᵢ`, which commute with `ι(A)`, `(∑ uᵢ zᵢ*) g (∑ zⱼ vⱼ) = 1`.

Consequently `R` is `I₀` (`PROP_000048`): a left ideal containing `a ≠ 0` contains the nonzero
idempotent `t s a`. -/

section

/-! ### Compressing an element of `R_133` by a fresh letter

For `b ∈ R_133 = K₀[M]` and a letter `y` that does not occur in `b`, `y* b y` is the scalar
`b_∅` (the coefficient of the empty word): in the word representation, `b y` applied to `w` is
`(b·∅)` followed by `y w`, and `y*` kills every word not starting with `y`. -/

namespace R_133

open CohnPath

variable (prm : R_133.Param.{u})

open scoped Classical in
/-- `y*` applied to `v · (y w)`, where `y` occurs in no word of `v`: only the empty-word
coefficient of `v` survives. -/
theorem stdS_app_eq (v : PMod prm.K Unit prm.X) (w : List prm.X) (y : prm.X)
    (hy : ∀ p ∈ v.support, y ∉ p.2) :
    stdS prm.K (sr prm) (sr prm) y (app prm (y :: w) v) = Finsupp.single ((), w) (v ((), [])) := by
  have hsingle : ∀ p ∈ v.support,
      stdS prm.K (sr prm) (sr prm) y (app prm (y :: w) (Finsupp.single p (v p)))
      = if p = ((), []) then Finsupp.single ((), w) (v p) else 0 := by
    intro p hp
    obtain ⟨u, q⟩ := p
    rw [app_single]
    cases q with
    | nil => simp
    | cons f q =>
        have hf : f ≠ y := fun h => hy _ hp (by simp [h])
        simp [hf]
  conv_lhs => rw [← Finsupp.sum_single v]
  rw [map_finsuppSum, map_finsuppSum, Finsupp.sum_congr (g2 := fun p a =>
    if p = ((), []) then Finsupp.single ((), w) a else 0) hsingle, Finsupp.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.mp h, Finsupp.single_zero]

open scoped Classical in
/-- **Fresh-letter compression.** For every `b ∈ R_133` there is a scalar `c` (the empty-word
coefficient of `b`) and a finite set `F` of letters with `y* b y = c` for every `y ∉ F`. -/
theorem exists_gS_mul_mul_gE_eq_algebraMap (b : R_133 prm) :
    ∃ (c : prm.K) (F : Finset prm.X), ∀ y ∉ F,
      gS prm y * b * gE prm y = algebraMap prm.K (R_133 prm) c := by
  set v := rep prm b (Finsupp.single ((), []) 1) with hv
  obtain ⟨F, hF⟩ := rep_commute_app prm b
  refine ⟨v ((), []), F ∪ v.support.biUnion (fun p => p.2.toFinset), fun y hy => ?_⟩
  rw [Finset.mem_union, not_or, Finset.mem_biUnion, not_exists] at hy
  have hy2 : ∀ p ∈ v.support, y ∉ p.2 := fun p hp hmem =>
    hy.2 p ⟨hp, List.mem_toFinset.mpr hmem⟩
  refine rep_injective prm ?_
  rw [AlgHom.commutes]
  refine end_ext fun p d => ?_
  obtain ⟨w₀, w⟩ := p
  have h1 : rep prm (gE prm y) (Finsupp.single (w₀, w) d)
      = app prm (y :: w) (d • Finsupp.single ((), []) 1) := by
    rw [rep_gE, stdE_single, ite_eq_left rfl, Finsupp.smul_single, smul_eq_mul, mul_one,
      app_single]
    rfl
  have h2 : rep prm b (app prm (y :: w) (d • Finsupp.single ((), []) 1)) =
      d • app prm (y :: w) v := by
    rw [← mul_apply_eq_comp, hF y hy.1 w, mul_apply_eq_comp, map_smul, map_smul]
  have h3 := stdS_app_eq prm v w y hy2
  rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, h1, h2, rep_gS, map_smul, h3]
  simp [Algebra.algebraMap_eq_smul_one, Finsupp.smul_single, mul_comm]

end R_133


end


/-- If every nonzero element `a` has `s a t = 1`, every nonzero left ideal contains a nonzero
idempotent; in particular the ring is `I₀`. -/
theorem P_48_of_forall_exists_mul_mul_eq_one {R : Type u} [Ring R]
    (h : ∀ a : R, a ≠ 0 → ∃ s t : R, s * a * t = 1) : P_48 R := by
  intro I hI
  obtain ⟨a, haI, haJ⟩ : ∃ a ∈ I, a ∉ Ring.jacobson R := by
    by_contra hc
    push Not at hc
    exact hI hc
  have ha0 : a ≠ 0 := fun h0 => haJ (h0 ▸ (Ring.jacobson R).zero_mem)
  obtain ⟨s, t, hst⟩ := h a ha0
  refine ⟨t * s * a, I.mul_mem_left _ haI, ?_, ?_⟩
  · change t * s * a * (t * s * a) = t * s * a
    calc t * s * a * (t * s * a) = t * (s * a * t) * s * a := by noncomm_ring
      _ = t * s * a := by rw [hst, mul_one]
  · intro h0
    have : s * a * (t * s * a) * t = 1 := by
      calc s * a * (t * s * a) * t = (s * a * t) * (s * a * t) := by noncomm_ring
        _ = 1 := by rw [hst, one_mul]
    rw [h0, mul_zero, zero_mul] at this
    exact ha0 (by rw [← one_mul a, ← this, zero_mul])

namespace R_133

variable {prm : R_133.Param.{u}} (δ : RingDerivation prm.K)

/-- `K[y; δ] → R_133[y; D]`, `c ↦ c`, `y ↦ y`. -/
noncomputable def diffPolyIncl : DiffPoly δ →+* DiffPoly (coeffDeriv (prm := prm) δ) :=
  DiffPoly.lift ((DiffPoly.C (coeffDeriv (prm := prm) δ)).comp (algebraMap prm.K (R_133 prm)))
    (DiffPoly.X (coeffDeriv (prm := prm) δ)) (fun a => by
      simp only [RingHom.comp_apply]
      rw [DiffPoly.X_mul_C, coeffDeriv_algebraMap])

theorem diffPolyIncl_monomial (n : ℕ) (a : prm.K) :
    diffPolyIncl δ (DiffPoly.monomial δ n a) =
      DiffPoly.C (coeffDeriv (prm := prm) δ) (algebraMap prm.K (R_133 prm) a) *
        DiffPoly.X (coeffDeriv (prm := prm) δ) ^ n := by
  rw [DiffPoly.monomial_eq, map_mul, map_pow, diffPolyIncl, DiffPoly.lift_C, DiffPoly.lift_X]
  rfl

/-- A constant killed by `D` commutes with `y`. -/
theorem commute_C_X {m : R_133 prm} (hm : coeffDeriv δ m = 0) :
    Commute (DiffPoly.C (coeffDeriv (prm := prm) δ) m) (DiffPoly.X (coeffDeriv (prm := prm) δ)) := by
  change _ = _
  rw [DiffPoly.X_mul_C, hm, map_zero, add_zero]

/-- A constant killed by `D` commutes with the image of `K[y; δ]`. -/
theorem commute_C_diffPolyIncl {m : R_133 prm} (hm : coeffDeriv δ m = 0) (g : DiffPoly δ) :
    Commute (DiffPoly.C (coeffDeriv (prm := prm) δ) m) (diffPolyIncl δ g) := by
  refine Finsupp.induction_linear
    (motive := fun f : ℕ →₀ prm.K => Commute (DiffPoly.C (coeffDeriv (prm := prm) δ) m)
      (diffPolyIncl δ f)) g ?_ ?_ ?_
  · exact (map_zero (diffPolyIncl δ)) ▸ Commute.zero_right _
  · intro f g hf hg
    exact (map_add (diffPolyIncl δ) f g) ▸ hf.add_right hg
  · intro n a
    change Commute _ (diffPolyIncl δ (DiffPoly.monomial δ n a))
    rw [diffPolyIncl_monomial]
    refine Commute.mul_right ?_ ((commute_C_X δ hm).pow_right n)
    change _ = _
    rw [← map_mul, ← map_mul, Algebra.commutes]

/-- A polynomial of degree `≤ N` is `∑_{j ≤ N} C (coeff j) * yʲ`. -/
theorem _root_.DartLean.DiffPoly.eq_sum_range_of_degLe {k : Type*} [Ring k] {d : RingDerivation k}
    {f : DiffPoly d} {N : ℕ} (hf : DiffPoly.DegLe d f N) :
    f = ∑ j ∈ Finset.range (N + 1), DiffPoly.C d (DiffPoly.coeff d f j) * DiffPoly.X d ^ j := by
  refine Finsupp.ext fun i => ?_
  change DiffPoly.coeff d f i = DiffPoly.coeff d (∑ j ∈ Finset.range (N + 1), _) i
  rw [DiffPoly.coeff_sum]
  simp_rw [← DiffPoly.monomial_eq, DiffPoly.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finset.mem_range, not_lt] at h
    exact hf i (by omega)

variable [CharZero prm.K]

/-- **`R_133[y; D]` is purely infinite**: every nonzero `a` has `s a t = 1`. -/
theorem exists_mul_mul_eq_one (hδ : ¬ δ.IsInner) {a : DiffPoly (coeffDeriv (prm := prm) δ)}
    (ha : a ≠ 0) : ∃ s t, s * a * t = 1 := by
  classical
  -- step 1: normalize the top coefficient to `1`
  obtain ⟨N, hNdeg, hN⟩ := DiffPoly.exists_degLe_coeff_ne_zero ha
  obtain ⟨c, hc, l, r, hlr⟩ := exists_mul_mul_eq_algebraMap prm hN
  set u := algebraMap prm.K (R_133 prm) c⁻¹ * l
  set Fp := DiffPoly.C (coeffDeriv (prm := prm) δ) u * a * DiffPoly.C (coeffDeriv (prm := prm) δ) r with hFp
  have hdeg1 : DiffPoly.DegLe (coeffDeriv (prm := prm) δ) (DiffPoly.C (coeffDeriv (prm := prm) δ) u * a) N := by
    have h := DiffPoly.degLe_mul (DiffPoly.degLe_C (d := coeffDeriv (prm := prm) δ) u) hNdeg
    rwa [Nat.zero_add] at h
  have hFdeg : DiffPoly.DegLe (coeffDeriv (prm := prm) δ) Fp N := by
    have h := DiffPoly.degLe_mul hdeg1 (DiffPoly.degLe_C (d := coeffDeriv (prm := prm) δ) r)
    rwa [Nat.add_zero] at h
  have hFtop : DiffPoly.coeff (coeffDeriv (prm := prm) δ) Fp N = 1 := by
    have h := DiffPoly.coeff_mul_top hdeg1 (DiffPoly.degLe_C (d := coeffDeriv (prm := prm) δ) r)
    rw [Nat.add_zero] at h
    rw [hFp, h, DiffPoly.coeff_C_mul, DiffPoly.coeff_C, ite_eq_left rfl, mul_assoc, mul_assoc,
      ← mul_assoc l, hlr, ← map_mul, inv_mul_cancel₀ hc, map_one]
  -- step 2: compress by a fresh letter
  have hcomp := fun j => exists_gS_mul_mul_gE_eq_algebraMap prm (DiffPoly.coeff (coeffDeriv (prm := prm) δ) Fp j)
  choose cj Fj hj using hcomp
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset ((Finset.range (N + 1)).biUnion Fj)
  have hyj : ∀ j ∈ Finset.range (N + 1), y ∉ Fj j := fun j hj' hmem =>
    hy (Finset.mem_biUnion.mpr ⟨j, hj', hmem⟩)
  set g : DiffPoly δ := ∑ j ∈ Finset.range (N + 1), DiffPoly.monomial δ j (cj j) with hg
  have hG : DiffPoly.C (coeffDeriv (prm := prm) δ) (gS prm y) * Fp * DiffPoly.C (coeffDeriv (prm := prm) δ) (gE prm y) = diffPolyIncl δ g := by
    conv_lhs => rw [DiffPoly.eq_sum_range_of_degLe hFdeg]
    rw [Finset.mul_sum, Finset.sum_mul, hg, map_sum]
    refine Finset.sum_congr rfl fun j hjm => ?_
    rw [diffPolyIncl_monomial, ← hj j y (hyj j hjm), mul_assoc, mul_assoc,
      ((commute_C_X δ (coeffDeriv_gE δ)).pow_right j).eq.symm, ← mul_assoc, ← mul_assoc,
      ← map_mul, ← map_mul]
  have hcN : cj N = 1 := by
    apply (algebraMap prm.K (R_133 prm)).injective
    rw [← hj N y (hyj N (Finset.self_mem_range_succ N)), hFtop, mul_one, gS_mul_gE_self, map_one]
  have hg0 : g ≠ 0 := by
    intro h0
    have h1 : DiffPoly.coeff δ g N = 0 := by rw [h0]; rfl
    rw [hg, DiffPoly.coeff_sum] at h1
    simp_rw [DiffPoly.coeff_monomial] at h1
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.self_mem_range_succ N), hcN] at h1
    exact one_ne_zero h1
  -- step 3: simplicity of `K[y; δ]` and distinct letters
  have : IsSimpleRing (DiffPoly δ) := DiffPoly.isSimpleRing_of_not_inner δ hδ
  obtain ⟨n, s, t, hst⟩ := SimpleRing.exists_sum_mul_mul_eq_one hg0
  set z : Fin n → prm.X := fun i => Infinite.natEmbedding prm.X i with hz
  have hzinj : Function.Injective z := fun i j h =>
    Fin.ext ((Infinite.natEmbedding prm.X).injective h)
  set S := ∑ i, diffPolyIncl δ (s i) * DiffPoly.C (coeffDeriv (prm := prm) δ) (gS prm (z i))
  set T := ∑ j, DiffPoly.C (coeffDeriv (prm := prm) δ) (gE prm (z j)) * diffPolyIncl δ (t j)
  have hCT : ∀ i, DiffPoly.C (coeffDeriv (prm := prm) δ) (gS prm (z i)) * T = diffPolyIncl δ (t i) := fun i => by
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · rw [← mul_assoc, ← map_mul, gS_mul_gE_self, map_one, one_mul]
    · intro j _ hji
      rw [← mul_assoc, ← map_mul, gS_mul_gE_of_ne prm (fun h => hji (hzinj h).symm), map_zero,
        zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hSGT : S * diffPolyIncl δ g * T = 1 := by
    rw [Finset.sum_mul, Finset.sum_mul]
    have : ∀ i, diffPolyIncl δ (s i) * DiffPoly.C (coeffDeriv (prm := prm) δ) (gS prm (z i)) * diffPolyIncl δ g * T =
        diffPolyIncl δ (s i * g * t i) := fun i => by
      rw [mul_assoc (diffPolyIncl δ (s i)), (commute_C_diffPolyIncl δ (coeffDeriv_gS δ) g).eq,
        ← mul_assoc, mul_assoc _ _ T, hCT, map_mul, map_mul]
    simp_rw [this]
    rw [← map_sum, hst, map_one]
  refine ⟨S * DiffPoly.C (coeffDeriv (prm := prm) δ) (gS prm y) * DiffPoly.C (coeffDeriv (prm := prm) δ) u, DiffPoly.C (coeffDeriv (prm := prm) δ) r * DiffPoly.C (coeffDeriv (prm := prm) δ) (gE prm y) * T,
    ?_⟩
  rw [← hSGT, ← hG, hFp]
  simp only [mul_assoc]

end R_133

end DartLean
