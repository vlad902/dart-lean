module

public import DartLean.Slop.CSContinuous.QuasiContinuousC2
public import DartLean.Slop.CSContinuous.QuasiContinuousSemiperfect
public import DartLean.Slop.ChainConditions.PFSemilocal
public import DartLean.Slop.RingProperties.P_25.Meta
public import DartLean.Slop.RingTheorems.T_100191
public import DartLean.Slop.Regular.StableRange
public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.RingProperties.P_38.Def
public import DartLean.Slop.RingProperties.P_11.Def

@[expose] public section

universe u

namespace DartLean

/-! # Semiperfect, semiprime, directly irreducible IN rings

In the nonlocal case, a nonzero primitive idempotent has a nonzero complementary
off-diagonal corner. The annihilator identity applied to a graph shows that the
Jacobson radical is singular. Modulo the radical, a regular element is then still
regular, hence invertible by Artinianity. The quasi-continuous co-Hopfian criterion
gives continuity.

The argument weakens primeness to semiprimeness and direct irreducibility. The
graph and radical arguments adapt Camillo–Nicholson–Yousif, *Ikeda–Nakayama rings*
(J. Algebra 226, 2000, Theorems 5 and 12). No published source for this exact rule is
known. -/

namespace T101550

open QuasiContinuousSemiperfect OrthogonalFinite

variable {R : Type u} [Ring R]

private theorem exists_cross (h11 : P_11 R) (h38 : P_38 R)
    {e : R} (he : IsIdempotentElem e) (h0 : e ≠ 0) (h1 : e ≠ 1) :
    ∃ r : R, (1 - e) * r * e ≠ 0 := by
  by_contra! h
  have h' (r : R) : e * r * (1 - e) = 0 := by
    refine h11 _ fun s => ?_
    calc
      e * r * (1 - e) * s * (e * r * (1 - e)) =
          e * r * ((1 - e) * s * e) * r * (1 - e) := by noncomm_ring
      _ = 0 := by rw [h]; simp
  have hc (r : R) : e * r = r * e := by
    have hr := h r
    have hr' := h' r
    rw [sub_mul, one_mul, sub_mul, sub_eq_zero] at hr
    rw [mul_sub, mul_one, sub_eq_zero] at hr'
    exact hr'.trans hr.symm
  exact (h38 e he hc).elim h0 h1

/-- The left IN identity factors an opposite-block element through a given graph element. -/
theorem eq_mul_of_cross (h : P_106.left R) {e w v : R} (he : IsIdempotentElem e)
    (hwe : w * e = w) (hev : e * v = 0)
    (hann : ∀ s : R, s * w = 0 → s * v = 0) : ∃ c : R, v = w * c := by
  let f := (1 : R) - e
  have hfe : f * e = 0 := by
    dsimp [f]
    rw [sub_mul, one_mul, he.eq, sub_self]
  have hfv : f * v = v := by
    dsimp [f]
    rw [sub_mul, one_mul, hev, sub_zero]
  have hann' : ∀ x ∈ Ideal.span {w + f} ⊓ Ideal.span {f}, x * v = 0 := by
    rintro x ⟨hx, hx'⟩
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    have hx'e : (s * (w + f)) * e = 0 := by
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hx'
      rw [← ht, mul_assoc, hfe, mul_zero]
    rw [mul_assoc, add_mul, hwe, hfe, add_zero] at hx'e
    rw [mul_assoc, add_mul, hfv]
    have hwv : w * v = 0 := by rw [← hwe, mul_assoc, hev, mul_zero]
    rw [hwv, zero_add, hann _ hx'e]
  obtain ⟨b, c, hb, hc, hbc⟩ := (h (Ideal.span {w + f}) (Ideal.span {f}) v).mp hann'
  have hb' := hb (w + f) (Ideal.mem_span_singleton_self _)
  have hc' := hc f (Ideal.mem_span_singleton_self _)
  rw [add_mul] at hb'
  refine ⟨-b, ?_⟩
  calc
    v = f * v := hfv.symm
    _ = f * b := by rw [hbc, mul_add, hc', add_zero]
    _ = w * (-b) := by rw [mul_neg, eq_neg_iff_add_eq_zero, add_comm, hb']

private theorem inf_span_ne_bot (h : P_106.left R) (h11 : P_11 R) (h38 : P_38 R)
    {a e b : R} (ha : a ∈ Ring.jacobson R) (he : IsIdempotentElem e)
    (hb : IsIdempotentElem b) (he0 : e ≠ 0) (he1 : e ≠ 1)
    (heb : e = b ∨ e * b = 0 ∧ b * e = 0) :
    leftAnnihilator {a * b} ⊓ Ideal.span {e} ≠ ⊥ := by
  intro hbot
  have key (s : R) (hs : s * (e * a * b) = 0) : s * e = 0 := by
    have hm : s * e ∈ leftAnnihilator {a * b} ⊓ Ideal.span {e} := by
      refine ⟨mem_leftAnnihilator_singleton.mpr ?_, Ideal.mem_span_singleton'.mpr ⟨s, rfl⟩⟩
      convert hs using 1; noncomm_ring
    simpa [hbot] using hm
  obtain ⟨v, hv, d, hd⟩ : ∃ v : R, v ≠ 0 ∧ ∃ d : R, v = v * (a * b * d) := by
    rcases heb with rfl | ⟨heb, _⟩
    · obtain ⟨r, hr⟩ := exists_cross h11 h38 he he0 he1
      let m := (1 - e) * r * e
      have hem : e * m = 0 := by
        dsimp [m]
        rw [← mul_assoc, ← mul_assoc, mul_sub, mul_one, he.eq, sub_self, zero_mul, zero_mul]
      have hma : (m * (a * e)) * e = m * (a * e) := by rw [mul_assoc _ (a * e), mul_assoc a, he.eq]
      obtain ⟨d, hd⟩ := eq_mul_of_cross h he hma hem fun s hs => by
        have hse : (s * ((1 - e) * r)) * (e * a * e) = 0 := by
          convert hs using 1; dsimp [m]; noncomm_ring
        have hz := key _ hse
        simpa [m, mul_assoc] using hz
      exact ⟨m, hr, d, hd.trans (mul_assoc m _ _)⟩
    · obtain ⟨d, hd⟩ := exists_mul_eq_of_annSplit_principal
        (IkedaNakayama.isAnnSplitRing_of_p106_left h) hb
        (w := e * a * b) (v := e) (by rw [mul_assoc, hb.eq]) heb key
      exact ⟨e, he0, d, hd.trans (by noncomm_ring)⟩
  have hj : a * b * d ∈ Ring.jacobson R :=
    Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ ha)
  obtain ⟨z, hz⟩ := (TauCeti.Ring.isUnit_one_sub_of_mem_jacobson hj).exists_right_inv
  have hvzero : v * (1 - a * b * d) = 0 := by rw [mul_sub, mul_one, sub_eq_zero]; exact hd
  apply hv
  calc
    v = v * ((1 - a * b * d) * z) := by rw [hz, mul_one]
    _ = 0 := by rw [← mul_assoc, hvzero, zero_mul]

private theorem jacobson_singular (h : P_106.left R) (h25 : P_25 R) (h11 : P_11 R)
    (h38 : P_38 R) (h23 : ¬ P_23 R) :
    ∀ a ∈ Ring.jacobson R, IsEssential (leftAnnihilator {a}) := by
  have hsplit := IkedaNakayama.isAnnSplitRing_of_p106_left h
  have hpot := isSemipotentRing_of_p25 h25
  obtain ⟨l, hprim, hpw, -, hsum⟩ :=
    exists_splitsIntoPrimitives_one (orthogonallyFinite_of_isArtinianRing_quotient h25.1)
  have hne1 (e : R) (hme : e ∈ l) : e ≠ 1 := by
    rintro rfl
    have hloc : IsLocalIdempotent (1 : R) :=
      isLocalIdempotent_of_isPrimitiveIdempotent hpot (hprim 1 hme)
    apply h23
    have : Nontrivial R := ⟨⟨1, 0, hloc.ne_zero⟩⟩
    constructor
    intro a b hab
    rcases hloc.mem_jacobson_or_isUnit a (one_mul a) (mul_one a) with ha | ⟨c, -, -, hc, hc'⟩
    · right
      have hb : 1 - a = b := by rw [← hab, add_comm, add_sub_cancel_right]
      exact hb ▸ TauCeti.Ring.isUnit_one_sub_of_mem_jacobson ha
    · exact Or.inl ⟨⟨a, c, hc, hc'⟩, rfl⟩
  have htop : spanSup l = ⊤ := by
    have hone : (1 : R) ∈ spanSup l := hsum ▸ sum_mem_spanSup l
    rw [eq_top_iff]
    intro x _
    simpa using (spanSup l).smul_mem x hone
  intro a ha
  have hkey : ∀ b ∈ l, a * b ∈ singularSubmodule R R := by
    intro b hb
    obtain ⟨K, hKT, hKess⟩ := exists_le_isEssentialIn_spanSup hsplit hprim hpw _
      (fun e he => inf_span_ne_bot h h11 h38 ha (hprim e he).isIdempotentElem
        (hprim b hb).isIdempotentElem (hprim e he).ne_zero (hne1 e he)
        (eq_or_orthogonal_of_pairwise hpw e he b hb))
    rw [htop] at hKess
    exact mem_singularSubmodule_self.mpr (IsEssential.mono hKT (isEssentialIn_top_iff.mp hKess))
  have hs : ∀ t : List R, (∀ x ∈ t, x ∈ l) → a * t.sum ∈ singularSubmodule R R := by
    intro t
    induction t with
    | nil => simp
    | cons b t ih =>
        intro ht
        rw [List.sum_cons, mul_add]
        exact Submodule.add_mem _ (hkey b (ht b List.mem_cons_self))
          (ih fun x hx => ht x (List.mem_cons_of_mem _ hx))
  have hsum' := hs l fun _ hx => hx
  rw [hsum, mul_one] at hsum'
  exact mem_singularSubmodule_self.mp hsum'

theorem left (h : P_106.left R) (h25 : P_25 R) (h11 : P_11 R)
    (h38 : P_38 R) (h23 : ¬ P_23 R) : P_92.left R ∧ P_83.left R := by
  have h83 : P_83.left R := by
    intro a ha
    let J := Ring.jacobson R
    let q := Ideal.Quotient.mk J
    have hj : ∀ b : R, q b * q a = 0 → q b = 0 := by
      intro b hb
      rw [← map_mul] at hb
      have hs := jacobson_singular h h25 h11 h38 h23 _ (Ideal.Quotient.eq_zero_iff_mem.mp hb)
      have hs' : IsEssential (leftAnnihilator {b}) :=
        hs.mono fun x hx => mem_leftAnnihilator_singleton.mpr (ha _
          (by rw [mul_assoc]; exact mem_leftAnnihilator_singleton.mp hx))
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (singular_le_jacobson_of_P_48 (isSemipotentRing_iff.mp (isSemipotentRing_of_p25 h25)) hs')
    have : IsArtinianRing (R ⧸ J) := h25.1
    apply isUnit_of_isUnit_quotient_jacobson R
    rw [← IsUnit.mem_submonoid_iff, IsArtinianRing.isUnitSubmonoid_eq_nonZeroDivisorsRight]
    intro x hx
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact hj b hx
  exact ⟨QCC2.P_92_left_of_P_109_of_P_83
    (p109_of_annSplit (IkedaNakayama.isAnnSplitRing_of_p106_left h)) h83, h83⟩

end T101550

variable {R : Type u} [Ring R]

@[dart_ring_theorem]
theorem T_101550 :
    P_106.right R ∧ P_25 R ∧ P_11 R ∧ P_38 R ∧ ¬ P_23 R → P_92.right R ∧ P_83.right R := by
  rintro ⟨h, h25, h11, h38, h23⟩
  exact T101550.left h (P_25.symmetric h25) (P_11.symmetric h11) (P_38.symmetric h38)
    (fun hloc => h23 ((SymmetricRingProperty.symmetric_iff' R P_23).mpr hloc))

theorem T_101550_mirror :
    P_106.left R ∧ P_25 R ∧ P_11 R ∧ P_38 R ∧ ¬ P_23 R → P_92.left R ∧ P_83.left R :=
  fun ⟨h, h25, h11, h38, h23⟩ => T101550.left h h25 h11 h38 h23

end DartLean
