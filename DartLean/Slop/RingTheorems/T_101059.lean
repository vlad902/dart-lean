module

public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.FPF.CommFPFHensel
public import DartLean.Slop.RingTheorems.T_618
public import DartLean.Slop.RingTheorems.T_101056

@[expose] public section

universe u

namespace DartLean

/-! # `T_101059` — countable ∧ commutative ∧ FPF ⟹ Goldie, fud, ACC and DCC on annihilators

**Citation.**  None for the rule as a whole: this project's own proof, assembled from Faith's
FPF theorem (C. Faith and P. Pillay, *Classification of Commutative FPF Rings*, Notas de
Matemática 4, Universidad de Murcia (1990), Theorem 2.21 (1) ⟹ (2): the classical quotient ring
of a commutative FPF ring is self-injective; formalized in `CommFPFHensel.injective_fractionRing`)
and Lawrence's countable self-injective argument (`T_618`).

**Proof.**  Let `R` be countable, commutative and FPF, and `Q = Q_cl(R) = FractionRing R`.
1. *ACC on annihilators.*  `Q` is self-injective (Faith–Pillay 2.21) and countable (a quotient of
   `R × R⁰`), so it has ACC on annihilators (Lawrence, `Lawrence.P_89_left_of_countable_of_injective`).
   For `X ⊆ R`, `ann_Q(X) = {r/s : r ∈ ann_R(X)}` and `ann_R(X) = ann_Q(X) ∩ R`, so an ascending
   chain of annihilators of `R` extends to one of `Q` and stabilizes with it
   (`T101059.P_89_left_of_fractionRing`).
2. *Finite uniform dimension.*  This needs no quotient ring: all ideals of `R` are two-sided, so an
   infinite independent family `(Iₙ)` of nonzero ideals gives, for each `E ⊆ ℕ`, an element `b_E`
   acting as the projection onto `⨁_{n ∈ E} Iₙ` (`FPFSocle.exists_proj`), and `E ↦ b_E` is
   injective, contradicting countability (`T101059.P_85_left_of_countable`).
3. *Goldie* = fud + ACC on annihilators (`T_116`), and *DCC on annihilators* follows from ACC on
   the opposite side (`T101056.P_90_left_of_P_89_right`), which is the same side here.

`Q` need not be quasi-Frobenius (`T_618`); only ACC on
annihilators of `Q` is needed.  Countability cannot be
dropped: an infinite product of fields is commutative, self-injective and FPF without finite
uniform dimension.  The mirror (FPF on the left) is `T_101059_left`.
-/

namespace T101059

section Comm

variable {R : Type u} [CommRing R]

local notation "Qc" => FractionRing R

/-- The classical quotient ring of a countable commutative ring is countable. -/
theorem countable_fractionRing [Countable R] : Countable Qc := by
  exact (IsLocalization.mk'_surjective (S := Qc) (nonZeroDivisors R)).countable

/-- **ACC on annihilators descends from `Q_cl(R)` to `R`.** -/
theorem P_89_left_of_fractionRing (hQ : P_89.left Qc) : P_89.left R := by
  intro f hann hmono
  choose X hX using hann
  let ι := algebraMap R Qc
  have hinj : Function.Injective ι := IsFractionRing.injective R Qc
  -- `q · ι x = 0 ↔ r x = 0` for `q · ι s = ι r`.
  have hcancel : ∀ (q : Qc) (r : R) (s : nonZeroDivisors R), q * ι s = ι r →
      ∀ x : R, q * ι x = 0 ↔ r * x = 0 := by
    intro q r s hqrs x
    have hu : IsUnit (ι s) := IsLocalization.map_units Qc s
    constructor
    · intro h
      apply hinj
      rw [map_mul, map_zero, ← hqrs, mul_right_comm, h, zero_mul]
    · intro h
      have : q * ι x * ι s = 0 := by
        rw [mul_right_comm, hqrs, ← map_mul, h, map_zero]
      exact (hu.mul_left_eq_zero).1 this
  let g : ℕ → Set Qc := fun n => {q | ∀ x ∈ ι '' X n, q * x = 0}
  have hgann : ∀ n, ∃ Y : Set Qc, g n = {a | ∀ x ∈ Y, a * x = 0} := fun n => ⟨_, rfl⟩
  have hgmono : ∀ n, g n ⊆ g (n + 1) := by
    intro n q hq
    obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj (nonZeroDivisors R) q
    have hr : r ∈ f n := by
      rw [hX n]
      intro y hy
      exact (hcancel q r s hrs y).1 (hq _ ⟨y, hy, rfl⟩)
    have hr' := hmono n hr
    rw [hX (n + 1)] at hr'
    rintro _ ⟨x, hx, rfl⟩
    exact (hcancel q r s hrs x).2 (hr' x hx)
  obtain ⟨n, hn⟩ := hQ g hgann hgmono
  refine ⟨n, fun a ha => ?_⟩
  have hga : ι a ∈ g (n + 1) := by
    rw [hX (n + 1)] at ha
    rintro _ ⟨x, hx, rfl⟩
    rw [← map_mul, ha x hx, map_zero]
  have hga' := hn hga
  rw [hX n]
  intro x hx
  apply hinj
  rw [map_mul, map_zero]
  exact hga' _ ⟨x, hx, rfl⟩

/-- **A countable commutative FPF ring has finite uniform dimension**: an infinite independent
family of nonzero ideals would give `2^ℵ₀` distinct projections `b_E`. -/
theorem P_85_left_of_countable [Countable R] (h79 : P_79.{u}.left R) : P_85.left R := by
  rintro ⟨I, hne, hind⟩
  have hrc : ∀ n, FPFSocle.RightClosed (I n) := fun n x hx r => by
    rw [mul_comm]
    exact (I n).smul_mem r hx
  choose b hb using FPFSocle.exists_proj h79 hrc hind
  have hx : ∀ n, ∃ x ∈ I n, x ≠ 0 := fun n => Submodule.exists_mem_ne_zero_of_ne_bot (hne n)
  choose x hxI hx0 using hx
  have hinj : Function.Injective b := by
    have key : ∀ E F : Set ℕ, b E = b F → E ⊆ F := fun E F hEF j hj => by
      by_contra hjF
      have h1 := (hb E j (x j) (hxI j)).1 hj
      have h2 := (hb F j (x j) (hxI j)).2 hjF
      rw [hEF, h2] at h1
      exact hx0 j h1.symm
    intro E F hEF
    exact (key E F hEF).antisymm (key F E hEF.symm)
  have : Countable (Set ℕ) := hinj.countable
  have hle := Cardinal.mk_le_aleph0 (α := Set ℕ)
  rw [Cardinal.mk_set, Cardinal.mk_nat] at hle
  exact (Cardinal.cantor _).not_ge hle

/-- **T_101059, commutative form**: a countable commutative left FPF ring has ACC on annihilators and
finite uniform dimension. -/
theorem P_89_left_and_P_85_left [Countable R] (h79 : P_79.{u}.left R) :
    P_89.left R ∧ P_85.left R := by
  have : Countable Qc := countable_fractionRing
  exact ⟨P_89_left_of_fractionRing (Lawrence.P_89_left_of_countable_of_injective
    (CommFPFHensel.injective_fractionRing h79)), P_85_left_of_countable h79⟩

end Comm

end T101059

variable {R : Type u} [Ring R]

/-- **T_101059, mirror** (`0:149 ∧ 0:1 ∧ 2:79 ⟹ 86, 89, 90, 85` on both sides): *countable ∧
commutative ∧ left FPF ⟹ Goldie, ACC annihilator, DCC annihilator, finite uniform dimension.* -/
theorem T_101059_left : P_149 R ∧ P_1 R ∧ P_79.{u}.left R →
    (P_86.left R ∧ P_86.right R) ∧ (P_89.left R ∧ P_89.right R) ∧
    (P_90.left R ∧ P_90.right R) ∧ (P_85.left R ∧ P_85.right R) := by
  rintro ⟨hc, hcomm, h79⟩
  have hcomm' : IsMulCommutative R := hcomm
  have : Countable R := hc
  have hlr : ∀ P : RingProperty.{u}, P.left R ↔ P.right R := fun P =>
    RingProperty.left_iff_right_of_isMulCommutative hcomm'
  let _ : CommRing R := IsMulCommutative.instCommRing
  obtain ⟨h89l, h85l⟩ := T101059.P_89_left_and_P_85_left (R := R) h79
  have h89r : P_89.right R := (hlr P_89).1 h89l
  have h85r : P_85.right R := (hlr P_85).1 h85l
  exact ⟨⟨T_116_mirror.2 ⟨h89l, h85l⟩, T_116.2 ⟨h89r, h85r⟩⟩, ⟨h89l, h89r⟩,
    ⟨T101056.P_90_left_of_P_89_right h89r, T101056.P_90_right_of_P_89_left h89l⟩, ⟨h85l, h85r⟩⟩

/-- **T_101059** (`0:149 ∧ 0:1 ∧ 3:79 ⟹ 3:86 ∧ 3:89 ∧ 3:90 ∧ 3:85`, both sides in Lean): *countable ∧
commutative ∧ FPF ⟹ Goldie, ACC annihilator, DCC annihilator, finite uniform dimension.* -/
@[dart_ring_theorem]
theorem T_101059 : P_149 R ∧ P_1 R ∧ P_79.{u}.right R →
    (P_86.left R ∧ P_86.right R) ∧ (P_89.left R ∧ P_89.right R) ∧
    (P_90.left R ∧ P_90.right R) ∧ (P_85.left R ∧ P_85.right R) := by
  rintro ⟨hc, hcomm, h79⟩
  exact T_101059_left ⟨hc, hcomm,
    (RingProperty.left_iff_right_of_isMulCommutative (P := P_79.{u}) hcomm).2 h79⟩

end DartLean
