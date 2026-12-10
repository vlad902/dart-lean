module

public import DartLean.Slop.Divisibility.PIRMininjective
public import DartLean.Slop.RingTheorems.T_100148
public import DartLean.Slop.RingTheorems.T_100238
public import DartLean.Slop.ChainConditions.PFSymmetry
public import DartLean.Slop.RingProperties.P_110.Def
public import DartLean.Slop.RingProperties.P_81.Def
public import DartLean.Slop.RingProperties.P_89.Meta
public import DartLean.Slop.RingTheorems.T_100836
public import DartLean.Slop.Divisibility.PIRBlocksHelpers
public import DartLean.Slop.Distributive.BezoutSerial
public import DartLean.Slop.RingProperties.P_25.Meta
public import DartLean.Slop.TauCetiBridge.Semiperfect
public import DartLean.Slop.RingProperties.P_179.Elementwise

@[expose] public section

/-! # The local case of "semiperfect left Bezout with ACC on left annihilators is right mininjective"

A local ring `A` whose principal left ideals form a chain, with ACC on left annihilators and a
nonzero `k` with `k J = 0`, has nilpotent radical.  Indeed `A_A` is uniform, hence CS on the left;
`k` makes `A` right Kasch (the unique maximal right ideal `J` has nonzero left annihilator
`l(J) ∋ k`).  By `T_100148` (CS on the left and right Kasch give left continuous) and `T_100238`
(left continuous with ACC on left annihilators gives semiprimary, Birkenmeier–Park–Rizvi,
Thm 2.1.35), `A` is semiprimary, so `J` is nilpotent.  Then
`PIRMininjective.exists_mul_eq_of_mul_jacobson_eq_zero` applies.
-/

universe u

namespace DartLean

open MulOpposite

namespace BezoutMininjective

variable {A : Type u} [Ring A] [IsLocalRing A]

omit [IsLocalRing A] in
/-- A ring whose principal left ideals form a chain is left CS (`A_A` is uniform). -/
theorem P_110_left_of_chain (hchain : ∀ a b : A, (∃ r, a = r * b) ∨ ∃ r, b = r * a) :
    P_110.left A := by
  intro I hI
  refine ⟨⊤, ⟨⊥, isCompl_top_bot⟩, le_top, fun K _ hK => ?_⟩
  obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨y, hyK, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  intro hbot
  rcases hchain x y with ⟨r, hr⟩ | ⟨r, hr⟩
  · have : x ∈ I ⊓ K := ⟨hxI, hr ▸ K.smul_mem r hyK⟩
    rw [hbot] at this
    exact hx0 (by simpa using this)
  · have : y ∈ I ⊓ K := ⟨hr ▸ I.smul_mem r hxI, hyK⟩
    rw [hbot] at this
    exact hy0 (by simpa using this)

/-- A local ring with a nonzero element killed by `J` on the right is right Kasch. -/
theorem P_81_right_of_local (hk : ∃ k : A, k ≠ 0 ∧ ∀ j ∈ Ring.jacobson A, k * j = 0) :
    P_81.right A := by
  change P_81.left Aᵐᵒᵖ
  apply p81_left_of_forall_isMaximal_ann
  intro m hm
  obtain ⟨k, hk0, hkJ⟩ := hk
  refine ⟨op k, fun h => hk0 (op_injective h), fun x hx => ?_⟩
  have hmeq := IsLocalRing.eq_nonunitsIdeal_of_isMaximal hm
  have hx' : ¬ IsUnit x := by rw [hmeq] at hx; exact hx
  have hxJ : x ∈ Ring.jacobson Aᵐᵒᵖ := IsLocalRing.mem_jacobson_of_not_isUnit hx'
  have hxJ' : x.unop ∈ Ring.jacobson A := by
    rw [← TauCeti.Ring.op_mem_jacobson_mulOpposite_iff, op_unop]
    exact hxJ
  rw [← op_unop x, ← op_mul, hkJ _ hxJ', op_zero]

/-- **Nilpotent radical.** -/
theorem exists_pow_jacobson_eq_bot (hchain : ∀ a b : A, (∃ r, a = r * b) ∨ ∃ r, b = r * a)
    (h89 : P_89.left A) (hk : ∃ k : A, k ≠ 0 ∧ ∀ j ∈ Ring.jacobson A, k * j = 0) :
    ∃ m, Ring.jacobson A ^ m = ⊥ := by
  obtain ⟨-, h92⟩ := T_100148 ⟨P_110_left_of_chain hchain, P_81_right_of_local hk⟩
  have : IsSemiprimaryRing A := T_100238 ⟨h92, h89⟩
  obtain ⟨m, hm⟩ : IsNilpotent (Ring.jacobson A) := IsSemiprimaryRing.isNilpotent
  exact ⟨m, by simpa using hm⟩

/-- **Local case**: two nonzero elements killed by `J` generate the same left ideal. -/
theorem exists_mul_eq_of_local (hchain : ∀ a b : A, (∃ r, a = r * b) ∨ ∃ r, b = r * a)
    (h89 : P_89.left A) {k b : A} (hkJ : ∀ j ∈ Ring.jacobson A, k * j = 0)
    (hbJ : ∀ j ∈ Ring.jacobson A, b * j = 0) (hk0 : k ≠ 0) : ∃ c, b = c * k := by
  obtain ⟨m, hm⟩ := exists_pow_jacobson_eq_bot hchain h89 ⟨k, hk0, hkJ⟩
  exact PIRMininjective.exists_mul_eq_of_mul_jacobson_eq_zero hchain hm hkJ hbJ hk0


/-! ### Reduction from a semiperfect left Bezout ring to its local corners -/

section Reduction

variable {R : Type u} [Ring R]

/-- A complete orthogonal family of local idempotents in a semiperfect ring. -/
theorem exists_local_family (h25 : P_25 R) :
    ∃ (n : ℕ) (c : Fin n → R), CompleteOrthogonalIdempotents c ∧ ∀ i, IsLocalIdempotent (c i) := by
  have horth : ¬ ∃ f : ℕ → R, OrthogonalIdempotents f ∧ ∀ n, f n ≠ 0 := by
    have hR := ContKasch.isSemiperfectRing_of_P_25 h25
    have : IsSemisimpleRing (R ⧸ Ring.jacobson R) := hR.1
    rintro ⟨f, hf, hf0⟩
    refine orthogonallyFinite_of_no_infinite_iSupIndep (R := R ⧸ Ring.jacobson R) ?_
      ⟨fun n => Ideal.Quotient.mk _ (f n), hf.map _, fun n h0 => hf0 n ?_⟩
    · rintro ⟨g, hg0, hg⟩
      exact Set.infinite_univ (α := ℕ)
        ((WellFoundedGT.finite_ne_bot_of_iSupIndep hg).subset fun n _ => hg0 n)
    · exact eq_zero_of_isIdempotentElem_of_mem_jacobson (hf.idem n)
        (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  obtain ⟨n, e, hcomp, hprim⟩ := exists_completeOrthogonalIdempotents_isPrimitiveIdempotent horth
  exact ⟨n, e, hcomp, fun i =>
    isLocalIdempotent_of_isPrimitiveIdempotent (isSemipotentRing_of_p25 h25) (hprim i)⟩

/-- A local idempotent of the opposite ring is a local idempotent. -/
theorem isLocalIdempotent_of_op {e : R} (h : IsLocalIdempotent (op e)) : IsLocalIdempotent e where
  isIdempotentElem := by
    have := h.isIdempotentElem
    change op e * op e = op e at this
    rw [← op_mul] at this
    exact op_injective this
  ne_zero := fun h0 => h.ne_zero (by rw [h0, op_zero])
  mem_jacobson_or_isUnit a hea hae := by
    have h1 : op e * op a = op a := by rw [← op_mul, hae]
    have h2 : op a * op e = op a := by rw [← op_mul, hea]
    rcases h.mem_jacobson_or_isUnit (op a) h1 h2 with hJ | ⟨b, hb1, hb2, hb3, hb4⟩
    · left
      exact TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mp hJ
    · right
      refine ⟨b.unop, ?_, ?_, ?_, ?_⟩
      · simpa using congrArg unop hb2
      · simpa using congrArg unop hb1
      · simpa using congrArg unop hb4
      · simpa using congrArg unop hb3

variable [IsBezout R]

open PIRSerial in
/-- **Moving into the corner.**  Let `R e` be uniserial for a local idempotent `e`.  Every nonzero
`x ∈ R e` generates the same left ideal as some nonzero element `y ∈ e R e`. -/
theorem exists_corner_gen (hfin : Module.length R (R ⧸ Ring.jacobson R) ≠ ⊤)
    (hB : BlockCond R) {n : ℕ} {c : Fin n → R} (hcomp : CompleteOrthogonalIdempotents c)
    (hcloc : ∀ i, IsLocalIdempotent (c i)) {e : R} (he : IsLocalIdempotent e)
    {x : R} (hxe : x * e = x) (hx0 : x ≠ 0) :
    ∃ y, e * y = y ∧ y * e = y ∧ y ≠ 0 ∧ Ideal.span {y} = Ideal.span {x} := by
  have hei := he.isIdempotentElem
  have hle : Ideal.span {x} ≤ Ideal.span {e} :=
    (Ideal.span_singleton_le_iff_mem _).mpr ((TauCeti.mem_span_singleton_iff_mul_eq_self hei).mpr hxe)
  obtain ⟨p, hp0', hmaxp⟩ := BezoutSerial.exists_span_eq_topKer hfin hei
    (isMaximal_topKernel_of_isLocalIdempotent he) (Submodule.fg_span_singleton x) hle
  have hp : Ideal.span {x} = Ideal.span {p} := hp0'
  have hp0 : p ≠ 0 := by
    rintro rfl
    apply hx0
    have : x ∈ Ideal.span {(0 : R)} := hp ▸ Ideal.mem_span_singleton_self x
    simpa using this
  have hmaxp' : (topKer p).IsMaximal := by
    rcases hmaxp with h | h
    · exact absurd (eq_zero_of_one_mem_topKer (by rw [h]; trivial)) hp0
    · exact h
  have hpe : p * e = p := by
    have : p ∈ Ideal.span {e} := hle (by rw [hp]; exact Ideal.mem_span_singleton_self p)
    exact (TauCeti.mem_span_singleton_iff_mul_eq_self hei).mp this
  -- some `e t` is not in `topKer p`
  have hex : ∃ t, e * t ∉ topKer p := by
    by_contra hcon
    push Not at hcon
    apply hp0
    refine eq_zero_of_one_mem_topKer ?_
    rw [← hcomp.complete]
    refine Submodule.sum_mem _ fun i _ => ?_
    rcases dichotomy hB (hcloc i) he with h0 | ⟨a, u, hca, hae, heu, huc, hau, hua⟩
    · have : c i * p = 0 := by
        have := h0 p
        rwa [mul_assoc, hpe] at this
      rw [mem_topKer]
      exact ⟨0, zero_mem _, by rw [this]; simp⟩
    · obtain ⟨j, hj, hju⟩ := hcon u
      rw [mem_topKer]
      refine ⟨a * j, (Ring.jacobson R).mul_mem_left a hj, ?_⟩
      rw [heu] at hju
      rw [← hau, mul_assoc, hju, ← mul_assoc]
  obtain ⟨t, ht⟩ := hex
  have hsup : topKer p ⊔ Ideal.span {e * t} = ⊤ := by
    refine hmaxp'.out.2 _ (lt_of_le_of_ne le_sup_left fun h => ht ?_)
    rw [h]
    exact Submodule.mem_sup_right (Ideal.mem_span_singleton_self _)
  have h1 : (1 : R) ∈ topKer p ⊔ Ideal.span {e * t} := hsup ▸ Submodule.mem_top
  obtain ⟨u, hu, z, hz, huz⟩ := Submodule.mem_sup.mp h1
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  obtain ⟨j, hj, hjp⟩ := hu
  obtain ⟨w, hw⟩ := TauCeti.Ring.isUnit_one_sub_of_mem_jacobson hj
  have hpy : p = ↑w⁻¹ * s * (e * t * p) := by
    have h2 : (1 - j) * p = s * (e * t) * p := by
      have h1u : 1 - u = s * (e * t) := by rw [← huz]; abel
      calc (1 - j) * p = p - j * p := by rw [sub_mul, one_mul]
        _ = p - u * p := by rw [hjp]
        _ = (1 - u) * p := by rw [sub_mul, one_mul]
        _ = s * (e * t) * p := by rw [h1u]
    calc p = (↑w⁻¹ * ↑w) * p := by simp
      _ = ↑w⁻¹ * ((1 - j) * p) := by rw [hw, mul_assoc]
      _ = ↑w⁻¹ * s * (e * t * p) := by rw [h2]; simp only [mul_assoc]
  have hy0 : e * t * p ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hpy
    exact hp0 hpy
  refine ⟨e * t * p, ?_, ?_, hy0, ?_⟩
  · rw [← mul_assoc, ← mul_assoc, hei.eq]
  · rw [mul_assoc, hpe]
  · rw [hp]
    refine le_antisymm ((Ideal.span_singleton_le_iff_mem _).mpr
      (Ideal.mem_span_singleton'.mpr ⟨e * t, rfl⟩)) ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    exact Ideal.mem_span_singleton'.mpr ⟨↑w⁻¹ * s, hpy.symm⟩

end Reduction

section Main

variable {R : Type u} [Ring R]

attribute [-instance] IsIdempotentElem.Corner.instAlgebra in
open PIRSerial in
/-- **A semiperfect left Bezout ring with ACC on left annihilators is right mininjective.**

Let `kR` be a minimal right ideal and `b` with `r(k) ⊆ r(b)`.  The left annihilator-side maximal
ideal `r(k)` yields a local idempotent `e` with `k e = k`, `b e = b`; as `R e` is uniserial
(`T_100836` and the block condition), `k` and `b` generate the same left ideals as elements
`yₖ, y_b` of the local corner `e R e` (`exists_corner_gen`), which is a local left chain ring with
ACC on left annihilators (`MP_7_P_89`) in which `exists_mul_eq_of_local` applies. -/
theorem P_179_right_of_semiperfect_bezout (h25 : P_25 R) (h67 : P_67.left R)
    (h89 : P_89.left R) : P_179.right R := by
  have hBez : IsBezout R := h67
  have hsemi : IsSemiperfectRing R := ContKasch.isSemiperfectRing_of_P_25 h25
  have : IsArtinianRing (R ⧸ Ring.jacobson R) := by
    have : IsSemisimpleRing (R ⧸ Ring.jacobson R) := hsemi.1
    infer_instance
  have hB : BlockCond R := PIRBlocks.blockCond_of_isBezout
  have h77 : P_77.left R := T_100836 ⟨h25, h67⟩
  obtain ⟨n, c, hcomp, hcloc⟩ := exists_local_family h25
  have hfin := length_ne_top_of_completeOrthogonalIdempotents hcomp fun i =>
    isMaximal_topKernel_of_isLocalIdempotent (hcloc i)
  change P_179.left Rᵐᵒᵖ
  rw [P_179_left_iff_elementwise]
  intro a ha b hb
  obtain ⟨k, rfl⟩ : ∃ k, a = op k := ⟨a.unop, rfl⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = op b' := ⟨b.unop, rfl⟩
  by_cases hb0 : b' = 0
  · exact ⟨0, by simp [hb0]⟩
  have hk0 : k ≠ 0 := by
    intro h
    apply ha.1
    simp [h]
  have hkJ : ∀ j ∈ Ring.jacobson R, k * j = 0 := fun j hj =>
    PIRMininjective.mul_eq_zero_of_isAtom ha hj
  have hbJ : ∀ j ∈ Ring.jacobson R, b' * j = 0 := by
    intro j hj
    have h1 : op j * op k = 0 := by rw [← op_mul, hkJ j hj, op_zero]
    have := congrArg unop (hb (op j) h1)
    simpa using this
  -- the maximal left ideal `{x | x * op k = 0}` of `Rᵐᵒᵖ`
  obtain ⟨e, he, hek, heb⟩ : ∃ e : R, IsLocalIdempotent e ∧ k * e = k ∧ b' * e = b' := by
    let φ := LinearMap.toSpanSingleton Rᵐᵒᵖ Rᵐᵒᵖ (op k)
    have hrange : LinearMap.range φ = Ideal.span {op k} :=
      LinearMap.range_toSpanSingleton (op k)
    have hsimple : IsSimpleModule Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ LinearMap.ker φ) := by
      have h1 : IsSimpleModule Rᵐᵒᵖ (LinearMap.range φ) := by
        rw [hrange]
        exact isSimpleModule_iff_isAtom.mpr ha
      exact (φ.quotKerEquivRange).isSimpleModule_iff.mpr h1
    have hm : Ideal.IsMaximal (LinearMap.ker φ) := ⟨isSimpleModule_iff_isCoatom.mp hsimple⟩
    have hsemiop : IsSemiperfectRing Rᵐᵒᵖ := ContKasch.isSemiperfectRing_of_P_25 (P_25.symmetric h25)
    obtain ⟨ε, hε, h1ε, -⟩ := ContKasch.exists_local_of_isMaximal hsemiop hm
    obtain ⟨e, rfl⟩ : ∃ e, ε = op e := ⟨ε.unop, rfl⟩
    have hker : ∀ x : Rᵐᵒᵖ, x ∈ LinearMap.ker φ ↔ x * op k = 0 := fun x => by
      simp [φ, LinearMap.mem_ker]
    have h1 := (hker _).mp h1ε
    have hk1 : k * (1 - e) = 0 := by
      have := congrArg unop h1
      simpa using this
    have hb1 : b' * (1 - e) = 0 := by
      have := congrArg unop (hb _ h1)
      simpa using this
    refine ⟨e, isLocalIdempotent_of_op hε, ?_, ?_⟩
    · rw [mul_sub, mul_one, sub_eq_zero] at hk1
      exact hk1.symm
    · rw [mul_sub, mul_one, sub_eq_zero] at hb1
      exact hb1.symm
  have hei := he.isIdempotentElem
  have hch : LChain e := lchain_of_P_77 hB h77 he
  obtain ⟨yk, hyk1, hyk2, hyk0, hykspan⟩ := exists_corner_gen hfin hB hcomp hcloc he hek hk0
  obtain ⟨yb, hyb1, hyb2, hyb0, hybspan⟩ := exists_corner_gen hfin hB hcomp hcloc he heb hb0
  obtain ⟨_, hloc⟩ := isLocalIdempotent_iff.mp he
  have : IsLocalRing hei.Corner := hloc
  have hmemC : ∀ y : R, e * y = y → y * e = y → y ∈ Subsemigroup.corner e := fun y h1 h2 =>
    (Subsemigroup.mem_corner_iff hei).mpr ⟨h1, h2⟩
  let K : hei.Corner := ⟨yk, hmemC yk hyk1 hyk2⟩
  let Bc : hei.Corner := ⟨yb, hmemC yb hyb1 hyb2⟩
  have hK0 : K ≠ 0 := fun h => hyk0 (congrArg Subtype.val h)
  have hspan_k : ∃ r, r * k = yk := Ideal.mem_span_singleton'.mp
    (hykspan ▸ Ideal.mem_span_singleton_self yk)
  have hspan_b : ∃ r, r * b' = yb := Ideal.mem_span_singleton'.mp
    (hybspan ▸ Ideal.mem_span_singleton_self yb)
  have hKJ : ∀ j ∈ Ring.jacobson hei.Corner, K * j = 0 := by
    intro j hj
    have hjR : j.val ∈ Ring.jacobson R := mem_jacobson_of_corner_mem_jacobson hei hj
    obtain ⟨r, hr⟩ := hspan_k
    apply Subtype.ext
    change yk * j.val = 0
    rw [← hr, mul_assoc, hkJ _ hjR, mul_zero]
  have hBJ : ∀ j ∈ Ring.jacobson hei.Corner, Bc * j = 0 := by
    intro j hj
    have hjR : j.val ∈ Ring.jacobson R := mem_jacobson_of_corner_mem_jacobson hei hj
    obtain ⟨r, hr⟩ := hspan_b
    apply Subtype.ext
    change yb * j.val = 0
    rw [← hr, mul_assoc, hbJ _ hjR, mul_zero]
  obtain ⟨d, hd⟩ := exists_mul_eq_of_local (PIRMininjective.corner_chain hei hch)
    (MP_7_P_89 hei h89) hKJ hBJ hK0
  have hyb : yb = d.val * yk := congrArg Subtype.val hd
  -- `b' ∈ R yb ⊆ R yk = R k`
  have hb'mem : b' ∈ Ideal.span {yb} := by
    rw [hybspan]; exact Ideal.mem_span_singleton_self b'
  obtain ⟨r1, hr1⟩ := Ideal.mem_span_singleton'.mp hb'mem
  obtain ⟨r2, hr2⟩ := hspan_k
  refine ⟨op (r1 * d.val * r2), ?_⟩
  rw [← op_mul, ← hr1, hyb, ← hr2]
  simp only [mul_assoc]

end Main

end BezoutMininjective

end DartLean
