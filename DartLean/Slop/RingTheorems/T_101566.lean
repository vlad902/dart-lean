module

public import DartLean.Slop.RingTheorems.T_100443
public import DartLean.RingProperties.P_40.Def
public import DartLean.Slop.RingProperties.P_25.Def
public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.RingProperties.P_106.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101566` — a semiperfect Abelian left FPF ring is left Ikeda–Nakayama

**Proof** (left-handed).  `⊇` always holds.  Let `I`, `K` be left ideals and `(I ∩ K) z = 0`.

*The test module.*  `N = {(-u z, u + v) : u ∈ I, v ∈ K} ⊆ R²` is a left submodule and
`X = R² / N` is finitely generated and faithful: `a X = 0` puts `(a, 0)` in `N`, so `u = -v ∈ I ∩ K`
and `a = -u z = 0`.  Every `g : X → R` is `(x, y) ↦ x p + y q` with `-(u z) p + (u + v) q = 0`
for `u ∈ I`, `v ∈ K`, i.e. `q ∈ r(K)` and `q - z p ∈ r(I)`.  Left FPF makes `X` a generator, so
`1 = ∑ xᵢ pᵢ + yᵢ qᵢ` for such pairs `(pᵢ, qᵢ)`.

*A central local idempotent `e`.*  Multiplying by `e` writes `e` as a sum of left multiples of the
corner elements `e pᵢ`, `e qᵢ`; they cannot all lie in `J(R)`, so one is a unit of the local corner
`eRe`.  If `e q w = e` then `K e = 0`, so `e z ∈ r(K)`.  If `e p w = e` then
`e z = z p w = q w - (q - z p) w ∈ r(K) + r(I)`.

*Semiperfect Abelian.*  `1 = ε₁ + ⋯ + εₙ` with local idempotents (semiperfect), central (Abelian),
so `z = ∑ εᵢ z ∈ r(I) + r(K)`.

The local case (`e = 1`: local ∧ left FPF ⟹ left IN) is the special case `n = 1`; it is not a
separate rule since local rings are semiperfect and Abelian.  Neither extra hypothesis can be
dropped: `M₂(ℤ_(2))` is semiperfect and left FPF but not left IN, and Abelian left FPF rings need
not be left IN either.

No published statement of this implication is known.
-/

namespace SemiperfectAbelianFPFIN

variable {R : Type u} [Ring R]

/-- The map `(u, v) ↦ (-(u z), u + v)` whose image on `I × K` is the relation module. -/
def relMap (z : R) : R × R →ₗ[R] R × R :=
  LinearMap.prod (-((LinearMap.toSpanSingleton R R z).comp (LinearMap.fst R R R)))
    (LinearMap.fst R R R + LinearMap.snd R R R)

theorem relMap_apply (z : R) (w : R × R) : relMap z w = (-(w.1 * z), w.1 + w.2) := by
  simp [relMap]

/-- The relation submodule `N = {(-(u z), u + v) : u ∈ I, v ∈ K}` of `R²`. -/
def relSub (I K : Ideal R) (z : R) : Submodule R (R × R) :=
  Submodule.map (relMap z) (Submodule.prod I K)

theorem mem_relSub {I K : Ideal R} {z : R} {w : R × R} :
    w ∈ relSub I K z ↔ ∃ u ∈ I, ∃ v ∈ K, ((-(u * z), u + v) : R × R) = w := by
  simp only [relSub, Submodule.mem_map, Submodule.mem_prod, relMap_apply]
  constructor
  · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact ⟨u, hu, v, hv, rfl⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact ⟨(u, v), ⟨hu, hv⟩, rfl⟩

/-- `R² / N` is faithful as soon as `z` kills `I ∩ K` on the right. -/
theorem faithful (I K : Ideal R) (z : R) (hz : ∀ y ∈ I ⊓ K, y * z = 0) :
    FaithfulSMul R ((R × R) ⧸ relSub I K z) := by
  refine ⟨fun {a a'} h => ?_⟩
  have h1 := h (Submodule.Quotient.mk ((1, 0) : R × R))
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at h1
  obtain ⟨u, hu, v, hv, he⟩ := mem_relSub.mp h1
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_sub_mk, sub_zero,
    Prod.mk.injEq] at he
  have huK : u ∈ K := by
    rw [eq_neg_of_add_eq_zero_left he.2]
    exact K.neg_mem hv
  rw [hz u (Submodule.mem_inf.mpr ⟨hu, huK⟩), neg_zero] at he
  exact (sub_eq_zero.mp he.1.symm)

/-- **The trace equation.**  In a left FPF ring, if `(I ∩ K) z = 0` then
`1 = ∑ xᵢ pᵢ + yᵢ qᵢ` with `-(u z) pᵢ + (u + v) qᵢ = 0` for all `u ∈ I`, `v ∈ K`. -/
theorem exists_trace (hfpf : P_79.left R) (I K : Ideal R) (z : R)
    (hz : ∀ y ∈ I ⊓ K, y * z = 0) :
    ∃ (n : ℕ) (x y p q : Fin n → R),
      (∀ i, ∀ u ∈ I, ∀ v ∈ K, -(u * z) * p i + (u + v) * q i = 0) ∧
      ∑ i, (x i * p i + y i * q i) = 1 := by
  classical
  set N := relSub I K z
  obtain ⟨n, f, hf⟩ := hfpf ((R × R) ⧸ N) inferInstance (faithful I K z hz)
  set g : Fin n → (R × R →ₗ[R] R) := fun i =>
    f.comp ((LinearMap.single R (fun _ => (R × R) ⧸ N) i).comp N.mkQ) with hgdef
  have hg : ∀ i w, g i w = w.1 * g i (1, 0) + w.2 * g i (0, 1) := by
    intro i w
    have : w = w.1 • ((1, 0) : R × R) + w.2 • ((0, 1) : R × R) := by ext <;> simp
    conv_lhs => rw [this]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  obtain ⟨v, hv⟩ := hf 1
  choose w hw using fun i => Submodule.Quotient.mk_surjective N (v i)
  refine ⟨n, fun i => (w i).1, fun i => (w i).2, fun i => g i (1, 0), fun i => g i (0, 1), ?_, ?_⟩
  · intro i u hu v' hv'
    have hmem : ((-(u * z), u + v') : R × R) ∈ N := mem_relSub.mpr ⟨u, hu, v', hv', rfl⟩
    have h0 : g i (-(u * z), u + v') = 0 := by
      simp only [hgdef, LinearMap.comp_apply, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero N).mpr hmem, map_zero]
    rw [hg] at h0
    exact h0
  · have hsum : f v = ∑ i, g i (w i) := by
      rw [← Finset.univ_sum_single v, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [hgdef, hw]
    refine (Finset.sum_congr rfl fun i _ => (hg i (w i)).symm).trans ?_
    rw [← hsum, hv]

/-- **The local piece.**  In a left FPF ring, for a central local idempotent `e` and
`(I ∩ K) z = 0`, the element `e z` lies in `r(I) + r(K)`. -/
theorem mem_sum_of_central_local (hfpf : P_79.left R) {e : R} (he : IsLocalIdempotent e)
    (hc : ∀ x, e * x = x * e) (I K : Ideal R) (z : R) (hz : ∀ y ∈ I ⊓ K, y * z = 0) :
    ∃ b c : R, (∀ x ∈ I, x * b = 0) ∧ (∀ x ∈ K, x * c = 0) ∧ e * z = b + c := by
  obtain ⟨n, x, y, p, q, hker, hsum⟩ := exists_trace hfpf I K z hz
  have hee := he.isIdempotentElem.eq
  have hcor : ∀ a, e * (e * a) = e * a ∧ (e * a) * e = e * a := fun a =>
    ⟨by rw [← mul_assoc, hee], by rw [mul_assoc, ← hc a, ← mul_assoc, hee]⟩
  -- `q ∈ r(K)` and `q - z p ∈ r(I)`.
  have hqK : ∀ i, ∀ k ∈ K, k * q i = 0 := fun i k hk => by
    simpa using hker i 0 I.zero_mem k hk
  have hqI : ∀ i, ∀ u ∈ I, u * (q i - z * p i) = 0 := fun i u hu => by
    have := hker i u hu 0 K.zero_mem
    rw [mul_sub, ← mul_assoc]
    rw [add_zero, neg_mul] at this
    rw [sub_eq_add_neg, add_comm]
    exact this
  -- Some `e pᵢ` or `e qᵢ` is a unit of the local corner.
  have hunit : ∃ i, (∃ w, e * w = w ∧ e * p i * w = e) ∨ (∃ w, e * w = w ∧ e * q i * w = e) := by
    by_contra hcon
    have hJ : ∀ a, (¬ ∃ w, e * w = w ∧ e * a * w = e) → e * a ∈ Ring.jacobson R := fun a ha => by
      rcases he.mem_jacobson_or_isUnit (e * a) (hcor a).1 (hcor a).2 with h | ⟨w, h1, _, h3, _⟩
      · exact h
      · exact absurd ⟨w, h1, h3⟩ ha
    have hmem : e ∈ Ring.jacobson R := by
      have : e = ∑ i, (x i * (e * p i) + y i * (e * q i)) := by
        conv_lhs => rw [← mul_one e, ← hsum]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_add, ← mul_assoc, ← mul_assoc, hc (x i), hc (y i), mul_assoc, mul_assoc]
      rw [this]
      refine Ideal.sum_mem _ fun i _ => Ideal.add_mem _ ?_ ?_
      · exact Ideal.mul_mem_left _ _ (hJ _ fun h => hcon ⟨i, Or.inl h⟩)
      · exact Ideal.mul_mem_left _ _ (hJ _ fun h => hcon ⟨i, Or.inr h⟩)
    exact he.not_mem_jacobson hmem
  obtain ⟨i, ⟨w, hw, hpw⟩ | ⟨w, hw, hqw⟩⟩ := hunit
  · -- `e z = z p w = q w - (q - z p) w`.
    refine ⟨-((q i - z * p i) * w), q i * w, fun u hu => ?_, fun k hk => ?_, ?_⟩
    · rw [mul_neg, ← mul_assoc, hqI i u hu, zero_mul, neg_zero]
    · rw [← mul_assoc, hqK i k hk, zero_mul]
    · have : e * z = z * p i * w := by
        calc e * z = z * (e * p i * w) := by rw [hpw, hc z]
          _ = z * p i * (e * w) := by rw [hc (p i)]; simp only [mul_assoc]
          _ = z * p i * w := by rw [hw]
      rw [this]
      noncomm_ring
  · -- `K e = 0`, so `e z ∈ r(K)`.
    refine ⟨0, e * z, fun u _ => mul_zero u, fun k hk => ?_, (zero_add _).symm⟩
    have hke : k * e = 0 := by
      rw [← hqw, ← mul_assoc, ← mul_assoc, ← hc k, mul_assoc e, hqK i k hk, mul_zero, zero_mul]
    rw [← mul_assoc, hke, zero_mul]

/-- **Semiperfect ∧ Abelian ∧ left FPF ⟹ left Ikeda–Nakayama.** -/
theorem P_106_left (h25 : P_25 R) (h40 : P_40 R) (h79 : P_79.left R) : P_106.left R := by
  obtain ⟨n, ε, hε, hloc⟩ := DuoPInjective.exists_completeOrthogonalIdempotents_of_P_25 h25
  intro B C a
  constructor
  · intro ha
    choose b c hb hc hbc using fun i => mem_sum_of_central_local h79 (hloc i)
      (fun x => h40 _ (hloc i).isIdempotentElem x) B C a ha
    refine ⟨∑ i, b i, ∑ i, c i, fun x hx => ?_, fun x hx => ?_, ?_⟩
    · rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun i _ => hb i x hx
    · rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun i _ => hc i x hx
    · rw [← Finset.sum_add_distrib, ← Finset.sum_congr rfl (fun i _ => hbc i), ← Finset.sum_mul,
        hε.complete, one_mul]
  · rintro ⟨b, c, hb, hc, rfl⟩ y hy
    rw [Submodule.mem_inf] at hy
    rw [mul_add, hb y hy.1, hc y hy.2, add_zero]

end SemiperfectAbelianFPFIN

variable {R : Type u} [Ring R]

/-- **T_101566** (matching `T_101566/LOG.yaml`, side codes `0 ∧ 0 ∧ 2 ⟹ 2`): *semiperfect ∧
Abelian ∧ left FPF ⟹ left Ikeda–Nakayama*. -/
@[dart_ring_theorem]
theorem T_101566 : P_25 R ∧ P_40 R ∧ P_79.left R → P_106.left R :=
  fun ⟨h25, h40, h79⟩ => SemiperfectAbelianFPFIN.P_106_left h25 h40 h79

/-- **T_101566, mirror** (side codes `0 ∧ 0 ∧ 3 ⟹ 3`): *semiperfect ∧ Abelian ∧ right FPF ⟹
right Ikeda–Nakayama*. -/
theorem T_101566_right : P_25 R ∧ P_40 R ∧ P_79.right R → P_106.right R :=
  fun ⟨h25, h40, h79⟩ => SemiperfectAbelianFPFIN.P_106_left (R := Rᵐᵒᵖ)
    (P_25.symmetric h25) (P_40.symmetric h40) h79

end DartLean
