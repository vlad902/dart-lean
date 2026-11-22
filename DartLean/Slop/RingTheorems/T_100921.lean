module

public import DartLean.Slop.Divisibility.BezoutOreHelpers
public import DartLean.Slop.Distributive.SerialHelpers
public import DartLean.Slop.Divisibility.PIRBlocksHelpers
public import DartLean.Slop.RingTheorems.T_99
public import DartLean.Slop.RingTheorems.T_100720
public import DartLean.Slop.RingTheorems.T_100836


@[expose] public section

universe u

namespace DartLean

/-! # `T_100921` — semiperfect ∧ left Bezout ∧ right ACCP ⟹ left Ore

**Citation.**  None: this project's own argument (DaRT's publications and the held texts on Ore,
Bezout and serial rings were searched; no source states the rule).  Background: by R. B. Warfield
Jr., *Serial rings and finitely presented modules*, J. Algebra 37 (1975) 187–222, Theorem 1.14, a
semiperfect left Bezout ring is a finite product of full matrix rings over local left serial
rings; that structure theorem does not give the Ore condition by itself (`P_94` fails `MP_2`), so
it is not cited as the source.  The formalization does not use the matrix-ring form: it works with
a complete family `e₁, …, eₙ` of local idempotents with every `R eᵢ` uniserial (`T_100836`) and
the block condition (`PIRBlocks.blockCond_of_isBezout`: `eᵢ R eⱼ = 0` unless `R eᵢ ≅ R eⱼ`).

**Proof.**  By `BezoutOre.P_94_left_of_sb` (stable range 1 from `T_99`, finite left
uniform dimension from `T_100720`) it suffices that `l(y) = 0 ⟹ r(y) = 0` in `R`
(`rightReg_of_leftReg`).

1. Each corner `S = eₘ R eₘ` is a local left chain ring (`R eₘ` uniserial), and it inherits ACC on
   principal right ideals from `R` (`corner_acc`).  `BezoutOre.rightReg_of_leftReg`:
   then `l(a) = 0 ⟹ r(a) = 0` in `S`.
2. **Matrices** (`BezoutOre.colInj_of_rowInj`): over such `S`, a square matrix killed by no nonzero
   row vector is killed by no nonzero column vector (a largest entry is left regular by
   `BezoutOre.exists_ann_mul`, hence right regular; clear its column and induct).
3. Let `l(a) = 0` and `a b = 0`; fix `m` and let `C` be the indices `k` with `R eₖ ≅ R eₘ`, via
   `uₖ ∈ eₘ R eₖ`, `vₖ ∈ eₖ R eₘ`, `uₖ vₖ = eₘ`, `vₖ uₖ = eₖ`.  The matrix `X = (uₖ a vₗ)` over
   `S` is killed by no nonzero row vector (`z ↦ Σ zₖ uₖ` and the block condition), so the column
   `(uₗ b eₘ)` vanishes, hence `b eₘ = Σₗ eₗ b eₘ = 0`.  Summing over `m`, `b = 0`.
-/

namespace SemiperfectBezoutOre

open NoethSerial SerialHelpers

variable {R : Type u} [Ring R]

/-- The corner of a uniserial `R e` is a left chain ring. -/
theorem corner_chain {e : R} (he : IsIdempotentElem e) (hcu : CU e) :
    ∀ x y : he.Corner, (∃ t, x = t * y) ∨ (∃ t, y = t * x) := by
  intro x y
  obtain ⟨hx1, hx2⟩ := (Subsemigroup.mem_corner_iff he).mp x.property
  obtain ⟨hy1, hy2⟩ := (Subsemigroup.mem_corner_iff he).mp y.property
  rcases hcu x.val y.val hx2 hy2 with ⟨r, hr⟩ | ⟨r, hr⟩
  · refine Or.inl ⟨⟨e * r * e, ⟨r, rfl⟩⟩, Subtype.ext ?_⟩
    have h : e * r * e * y.val = x.val := by rw [mul_assoc (e * r), hy1, mul_assoc, ← hr, hx1]
    exact h.symm
  · refine Or.inr ⟨⟨e * r * e, ⟨r, rfl⟩⟩, Subtype.ext ?_⟩
    have h : e * r * e * x.val = y.val := by rw [mul_assoc (e * r), hx1, mul_assoc, ← hr, hy1]
    exact h.symm

/-- A corner inherits ACC on principal right ideals (in the weak form used by
`BezoutOre.rightReg_of_leftReg`). -/
theorem corner_acc (h88 : P_88.right R) {e : R} (he : IsIdempotentElem e) :
    ∀ c : ℕ → he.Corner, (∀ k, ∃ r, c k = c (k + 1) * r) → ∃ m r, c (m + 1) = c m * r := by
  intro c hc
  have : WellFoundedGT {I : Ideal Rᵐᵒᵖ // I.IsPrincipal} := h88
  let f : ℕ →o {I : Ideal Rᵐᵒᵖ // I.IsPrincipal} :=
    ⟨fun k => ⟨Ideal.span {MulOpposite.op (c k).val}, ⟨_, rfl⟩⟩, monotone_nat_of_le_succ fun k => by
      obtain ⟨r, hr⟩ := hc k
      change Ideal.span {MulOpposite.op (c k).val} ≤ Ideal.span {MulOpposite.op (c (k + 1)).val}
      rw [Ideal.span_singleton_le_iff_mem]
      refine Ideal.mem_span_singleton'.mpr ⟨MulOpposite.op r.val, ?_⟩
      rw [hr]; rfl⟩
  obtain ⟨n, hn⟩ := WellFoundedGT.monotone_chain_condition f
  have heq : Ideal.span {MulOpposite.op (c n).val} = Ideal.span {MulOpposite.op (c (n + 1)).val} :=
    congrArg Subtype.val (hn (n + 1) (Nat.le_succ n))
  have hmem : MulOpposite.op (c (n + 1)).val ∈ Ideal.span {MulOpposite.op (c n).val} :=
    heq ▸ Ideal.mem_span_singleton_self _
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hmem
  have hs' : (c (n + 1)).val = (c n).val * s.unop := by
    simpa using congrArg MulOpposite.unop hs.symm
  refine ⟨n, ⟨e * s.unop * e, ⟨s.unop, rfl⟩⟩, Subtype.ext ?_⟩
  obtain ⟨-, hc2⟩ := (Subsemigroup.mem_corner_iff he).mp (c n).property
  obtain ⟨-, hc2'⟩ := (Subsemigroup.mem_corner_iff he).mp (c (n + 1)).property
  change (c (n + 1)).val = (c n).val * (e * s.unop * e)
  rw [← mul_assoc, ← mul_assoc, hc2, ← hs', hc2']

/-- **`l(a) = 0 ⟹ r(a) = 0`** in a ring with a complete family of orthogonal idempotents with
uniserial `R eᵢ`, the block condition, and ACC on principal right ideals. -/
theorem rightReg_of_leftReg {κ : Type*} [Fintype κ] {e : κ → R}
    (he : CompleteOrthogonalIdempotents e) (hcu : ∀ l, CU (e l)) (hB : PIRSerial.BlockCond R)
    (h88 : P_88.right R) (a : R) (ha : ∀ z, z * a = 0 → z = 0) (b : R) (hab : a * b = 0) :
    b = 0 := by
  classical
  have hidem := he.idem
  have hloc : ∀ m, e m ≠ 0 → IsLocalIdempotent (e m) := fun m hm =>
    isLocalIdempotent_of_chain (hidem m) hm (chain_of_cu (hidem m) (hcu m))
  have hblock : ∀ m l, ¬ Rel e m l → ∀ r, e m * r * e l = 0 := by
    intro m l h r
    by_cases hm : e m = 0
    · rw [hm, zero_mul, zero_mul]
    by_cases hl : e l = 0
    · rw [hl, mul_zero]
    rcases PIRSerial.dichotomy hB (hloc m hm) (hloc l hl) with h0 | ⟨x, y, h1, h2, h3, h4, h5, h6⟩
    · exact h0 r
    · exact absurd ⟨x, y, h1, h2, h3, h4, h5, h6⟩ h
  have hsum : ∑ l, e l = 1 := he.complete
  have key : ∀ m, b * e m = 0 := by
    intro m
    by_cases hm : e m = 0
    · rw [hm, mul_zero]
    have hf := hidem m
    have : IsLocalRing hf.Corner :=
      Corner.isLocalRing_corner_of_chain hf hm (chain_of_cu hf (hcu m))
    have hch := corner_chain hf (hcu m)
    have hP := BezoutOre.rightReg_of_leftReg hch (corner_acc h88 hf)
    set C : Finset κ := Finset.univ.filter (fun k => Rel e m k) with hC
    have hrelC : ∀ k : {k // k ∈ C}, Rel e m k.val := fun k => (Finset.mem_filter.mp k.property).2
    choose u v hu1 hu2 hv1 hv2 huv hvu using hrelC
    have hfm1 : ∀ x : hf.Corner, e m * x.val = x.val := fun x =>
      ((Subsemigroup.mem_corner_iff hf).mp x.property).1
    have hfm2 : ∀ x : hf.Corner, x.val * e m = x.val := fun x =>
      ((Subsemigroup.mem_corner_iff hf).mp x.property).2
    -- the matrix
    let X : {k // k ∈ C} → {k // k ∈ C} → hf.Corner := fun k l =>
      ⟨u k * a * v l, (Subsemigroup.mem_corner_iff hf).mpr
        ⟨by rw [← mul_assoc, ← mul_assoc, hu1], by rw [mul_assoc, hv2]⟩⟩
    have hXv : ∀ k l, (X k l).val = u k * a * v l := fun _ _ => rfl
    have huv0 : ∀ k l : {k // k ∈ C}, k ≠ l → u k * v l = 0 := by
      intro k l hkl
      rw [← hu2 k, ← hv1 l, mul_assoc, ← mul_assoc (e k.val),
        he.ortho (fun h => hkl (Subtype.ext h)), zero_mul, mul_zero]
    -- no nonzero row vector kills `X`
    have hrow : ∀ z : {k // k ∈ C} → hf.Corner, (∀ l, ∑ k, z k * X k l = 0) → z = 0 := by
      intro z hz
      set w := ∑ k, (z k).val * u k with hw
      have hwa : w * a = 0 := by
        have hexp : w * a = ∑ l, w * a * e l := by rw [← Finset.mul_sum, hsum, mul_one]
        rw [hexp]
        refine Finset.sum_eq_zero fun l _ => ?_
        by_cases hl : l ∈ C
        · have hval := congrArg Subtype.val (hz ⟨l, hl⟩)
          rw [DartLean.SerialSemiprimeSI.val_sum] at hval
          change ∑ k, (z k).val * (u k * a * v ⟨l, hl⟩) = 0 at hval
          calc w * a * e l = w * a * (v ⟨l, hl⟩ * u ⟨l, hl⟩) := by rw [hvu]
            _ = (∑ k, (z k).val * (u k * a * v ⟨l, hl⟩)) * u ⟨l, hl⟩ := by
                rw [hw, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
                exact Finset.sum_congr rfl fun k _ => by noncomm_ring
            _ = 0 := by rw [hval, zero_mul]
        · have hnr : ¬ Rel e m l := fun h => hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          rw [hw, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_eq_zero fun k _ => ?_
          calc (z k).val * u k * a * e l = (z k).val * (e m * (u k * a) * e l) := by
                rw [← mul_assoc (e m), hu1]; noncomm_ring
            _ = 0 := by rw [hblock m l hnr, mul_zero]
      have hw0 : w = 0 := ha w hwa
      funext k
      apply Subtype.ext
      have hwv : w * v k = (z k).val := by
        rw [hw, Finset.sum_mul, Finset.sum_eq_single k]
        · rw [mul_assoc, huv, hfm2]
        · intro k' _ hk'
          rw [mul_assoc, huv0 k' k hk', mul_zero]
        · intro h; exact absurd (Finset.mem_univ k) h
      rw [← hwv, hw0, zero_mul]
      rfl
    -- the column `(u_l b e_m)` is killed by `X`
    let q : {k // k ∈ C} → hf.Corner := fun l =>
      ⟨u l * b * e m, (Subsemigroup.mem_corner_iff hf).mpr
        ⟨by rw [← mul_assoc, ← mul_assoc, hu1], by rw [mul_assoc, hf.eq]⟩⟩
    have hnot : ∀ l, l ∉ C → ∀ r, e l * r * e m = 0 := by
      intro l hl r
      refine hblock l m (fun h => hl ?_) r
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩
    have hcol : ∀ k, ∑ l, X k l * q l = 0 := by
      intro k
      apply Subtype.ext
      rw [DartLean.SerialSemiprimeSI.val_sum]
      change ∑ l, u k * a * v l * (u l * b * e m) = 0
      have h1 : ∀ l : {k // k ∈ C}, u k * a * v l * (u l * b * e m) =
          u k * a * (e l.val * b * e m) := fun l => by
        rw [← hvu l]; noncomm_ring
      simp only [h1]
      rw [Finset.sum_coe_sort C (fun l => u k * a * (e l * b * e m)), hC, Finset.sum_filter]
      have h2 : ∀ l, (if Rel e m l then u k * a * (e l * b * e m) else 0) =
          u k * a * (e l * b * e m) := by
        intro l
        split_ifs with h
        · rfl
        · rw [hnot l (fun hl => h (Finset.mem_filter.mp hl).2), mul_zero]
      simp only [h2]
      rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul, hsum, one_mul, ← mul_assoc,
        mul_assoc (u k) a b, hab, mul_zero, zero_mul]
    have hq := BezoutOre.colInj_of_rowInj hch hP _ {k // k ∈ C} {k // k ∈ C} rfl rfl X hrow q hcol
    have hel : ∀ l, e l * b * e m = 0 := by
      intro l
      by_cases hl : l ∈ C
      · have h0 : u ⟨l, hl⟩ * b * e m = 0 := congrArg Subtype.val (congrFun hq ⟨l, hl⟩)
        have h' : v ⟨l, hl⟩ * u ⟨l, hl⟩ * b * e m = v ⟨l, hl⟩ * (u ⟨l, hl⟩ * b * e m) := by
          noncomm_ring
        rw [← hvu ⟨l, hl⟩, h', h0, mul_zero]
      · exact hnot l hl b
    calc b * e m = (∑ l, e l) * b * e m := by rw [hsum, one_mul]
      _ = ∑ l, e l * b * e m := by rw [Finset.sum_mul, Finset.sum_mul]
      _ = 0 := Finset.sum_eq_zero fun l _ => hel l
  calc b = b * ∑ m, e m := by rw [hsum, mul_one]
    _ = 0 := by rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun m _ => key m

end SemiperfectBezoutOre

variable {R : Type u} [Ring R]

/-- **T_100921** (`LOG.yaml`, DaRT side codes `0:25 ∧ 2:67 ∧ 3:88 ⟹ 2:94`): *semiperfect ∧ left
Bezout ∧ ACC on principal right ideals ⟹ left Ore*. -/
@[dart_ring_theorem]
theorem T_100921 : P_25 R ∧ P_67.left R ∧ P_88.right R → P_94.left R := by
  rintro ⟨h25, h67, h88⟩
  have : IsBezout R := h67
  have : IsArtinianRing (R ⧸ Ring.jacobson R) := h25.1
  obtain ⟨κ, _, e, he, hcu⟩ := NoethSerial.exists_family_left (T_100836 ⟨h25, h67⟩)
  have hB : PIRSerial.BlockCond R := PIRBlocks.blockCond_of_isBezout
  refine BezoutOre.P_94_left_of_sb (T_99 h25.1) (T_100720 ⟨h25.1, h67⟩)
    fun d y _ hyd w hw => ?_
  exact SemiperfectBezoutOre.rightReg_of_leftReg he hcu hB h88 y
    (fun z hz => (mem_nonZeroDivisors_iff.mp hyd).2 z (by rw [← mul_assoc, hz, zero_mul])) w hw

/-- The mirror of `T_100921`: *semiperfect ∧ right Bezout ∧ ACC on principal left ideals ⟹
right Ore*. -/
theorem T_100921_right : P_25 R ∧ P_67.right R ∧ P_88.left R → P_94.right R :=
  fun ⟨h25, h67, h88⟩ => T_100921 (R := Rᵐᵒᵖ)
    ⟨P_25.symmetric h25, h67, (RingProperty.left_iff_right_op R).mp h88⟩

end DartLean
