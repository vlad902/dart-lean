module

public import DartLean.Slop.FPF.FPFSocleFinite
public import DartLean.Slop.RingTheorems.T_100376
public import DartLean.Slop.RingTheorems.T_116
public import DartLean.Slop.RingTheorems.T_254
public import DartLean.Slop.RingProperties.P_90.Def
public import DartLean.RingProperties.P_149.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101056` — countable ∧ semiprime ∧ right FPF ⟹ Goldie, fud, Ore, ACC and DCC on annihilators

**Citation.**  None for the rule as a whole: this project's own proof.  The Goldie step is Faith–Page Theorem 3.4(1) +
Corollary 3.16B (`T_100376`).

**Proof.**
1. *Countable FPF rings are centrally orthogonally finite*
   (`T101056.noInfCentralOrth_of_countable`).  If `e₀, e₁, …` are orthogonal nonzero central
   idempotents of a left FPF ring `B`, the two-sided ideals `B eₙ` are independent, so for every
   `E ⊆ ℕ` left FPF gives `b_E` acting on the right as the projection onto `⨁_{n ∈ E} B eₙ`
   (`FPFSocle.exists_proj`).  Then `eₙ b_E = eₙ` for `n ∈ E` and `= 0` otherwise, so `E ↦ b_E`
   is injective and `|B| ≥ 2^ℵ₀`.
2. *Goldie on both sides*: Faith–Page 3.4(1)/3.16B in the form `T_100376_general` (semiprime,
   right FPF, no infinite orthogonal family of nonzero central idempotents of `Rᵐᵒᵖ`).
3. *fud and ACC on annihilators, both sides*: the two conjuncts of Goldie (`T_116`).
4. *Ore, both sides*: Goldie's theorem (`T_254`) for `R` and `Rᵐᵒᵖ`.
5. *DCC on annihilators, both sides*: `X ↦ r(X)` is an antitone bijection from left to right
   annihilators, so ACC on right annihilators gives DCC on left annihilators
   (`T101056.P_90_left_of_P_89_right`) and mirror.

The proof does not need `Qˡ_max` to be semisimple or countable.
The mirror (left FPF) is `T_101056_left`.
-/

open MulOpposite

namespace T101056

/-- **ACC on right annihilators ⟹ DCC on left annihilators.** -/
theorem P_90_left_of_P_89_right {R : Type u} [Ring R] (h : P_89.right R) : P_90.left R := by
  intro f hann hmono
  choose X hX using hann
  let g : ℕ → Set Rᵐᵒᵖ := fun n => {a : Rᵐᵒᵖ | ∀ x ∈ op '' f n, a * x = 0}
  obtain ⟨n, hn⟩ := h g (fun n => ⟨op '' f n, rfl⟩) (fun n a ha x hx => by
    obtain ⟨y, hy, rfl⟩ := hx
    exact ha _ ⟨y, hmono n hy, rfl⟩)
  refine ⟨n, fun a ha => ?_⟩
  rw [hX (n + 1)]
  intro x hx
  have hxg : op x ∈ g (n + 1) := by
    rintro _ ⟨y, hy, rfl⟩
    rw [hX (n + 1)] at hy
    rw [← op_mul, hy x hx, op_zero]
  have := hn hxg (op a) ⟨a, ha, rfl⟩
  rw [← op_mul] at this
  exact op_injective (this.trans op_zero.symm)

/-- **ACC on left annihilators ⟹ DCC on right annihilators.** -/
theorem P_90_right_of_P_89_left {R : Type u} [Ring R] (h : P_89.left R) : P_90.right R :=
  (RingProperty.right_iff_left_op R).2
    (P_90_left_of_P_89_right ((RingProperty.left_iff_right_op R).1 h))

/-- **A countable left FPF ring has no infinite orthogonal family of nonzero central
idempotents.** -/
theorem noInfCentralOrth_of_countable {B : Type u} [Ring B] [Countable B]
    (hfpf : P_79.{u}.left B) : FPFGoldie.NoInfCentralOrth B := by
  rintro ⟨e, hid, hc, h0, horth⟩
  let I : ℕ → Ideal B := fun n => Ideal.span {e n}
  have hmem : ∀ n x, x ∈ I n ↔ x * e n = x := fun n x => by
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hx
      rw [mul_assoc, (hid n).eq]
    · exact Ideal.mem_span_singleton'.2 ⟨x, hx⟩
  have hrc : ∀ n, FPFSocle.RightClosed (I n) := fun n x hx r => by
    rw [hmem] at hx ⊢
    rw [mul_assoc, ← hc n r, ← mul_assoc, hx]
  have hind : iSupIndep I := by
    intro i
    have hle : (⨆ j, ⨆ (_ : j ≠ i), I j) ≤ LinearMap.ker (LinearMap.mulRight B (e i)) :=
      iSup_le fun j => iSup_le fun hji => fun x hx => by
        rw [hmem] at hx
        rw [LinearMap.mem_ker, LinearMap.mulRight_apply, ← hx, mul_assoc, horth j i hji,
          mul_zero]
    refine Disjoint.mono_right hle ?_
    rw [Submodule.disjoint_def]
    intro x hx hx'
    rw [hmem] at hx
    rw [LinearMap.mem_ker, LinearMap.mulRight_apply] at hx'
    rw [← hx, hx']
  choose b hb using FPFSocle.exists_proj hfpf hrc hind
  have hinj : Function.Injective b := by
    intro E F hEF
    have key : ∀ E F : Set ℕ, b E = b F → E ⊆ F := fun E F hEF j hj => by
      by_contra hjF
      have h1 := (hb E j (e j) ((hmem j _).2 (hid j).eq)).1 hj
      have h2 := (hb F j (e j) ((hmem j _).2 (hid j).eq)).2 hjF
      rw [hEF, h2] at h1
      exact h0 j h1.symm
    exact (key E F hEF).antisymm (key F E hEF.symm)
  have : Countable (Set ℕ) := hinj.countable
  have hle := Cardinal.mk_le_aleph0 (α := Set ℕ)
  rw [Cardinal.mk_set, Cardinal.mk_nat] at hle
  exact (Cardinal.cantor _).not_ge hle

end T101056

variable {R : Type u} [Ring R]

/-- **T_101056** (side codes `0:149 ∧ 0:11 ∧ 3:79 ⟹ 2,3:86 ∧ 2,3:85 ∧ 2,3:94 ∧ 2,3:89 ∧ 2,3:90`):
*countable ∧ semiprime ∧ right FPF ⟹ Goldie, finite uniform dimension, Ore, ACC annihilator and
DCC annihilator, all on both sides.* -/
@[dart_ring_theorem]
theorem T_101056 : P_149 R ∧ P_11 R ∧ P_79.{u}.right R →
    (P_86.left R ∧ P_86.right R) ∧ (P_85.left R ∧ P_85.right R) ∧
    (P_94.left R ∧ P_94.right R) ∧ (P_89.left R ∧ P_89.right R) ∧
    (P_90.left R ∧ P_90.right R) := by
  rintro ⟨hc, h11, h79⟩
  have : Countable Rᵐᵒᵖ := (P_149.symmetric hc : Countable Rᵐᵒᵖ)
  obtain ⟨hGl, hGr⟩ := T_100376_general h79 h11 (T101056.noInfCentralOrth_of_countable h79)
  obtain ⟨h89l, h85l⟩ := T_116_mirror.1 hGl
  obtain ⟨h89r, h85r⟩ := T_116.1 hGr
  have h11' : P_11 Rᵐᵒᵖ := (SymmetricRingProperty.symmetric_iff' R P_11).1 h11
  have h94r : P_94.right R := T_254 (R := Rᵐᵒᵖ) ⟨(RingProperty.right_iff_left_op R).1 hGr, h11'⟩
  exact ⟨⟨hGl, hGr⟩, ⟨h85l, h85r⟩, ⟨T_254 ⟨hGl, h11⟩, h94r⟩, ⟨h89l, h89r⟩,
    ⟨T101056.P_90_left_of_P_89_right h89r, T101056.P_90_right_of_P_89_left h89l⟩⟩

/-- **T_101056, mirror** (left FPF). -/
theorem T_101056_left : P_149 R ∧ P_11 R ∧ P_79.{u}.left R →
    (P_86.left R ∧ P_86.right R) ∧ (P_85.left R ∧ P_85.right R) ∧
    (P_94.left R ∧ P_94.right R) ∧ (P_89.left R ∧ P_89.right R) ∧
    (P_90.left R ∧ P_90.right R) := by
  rintro ⟨hc, h11, h79⟩
  have h := T_101056 (R := Rᵐᵒᵖ) ⟨P_149.symmetric hc,
    (SymmetricRingProperty.symmetric_iff' R P_11).1 h11, (RingProperty.left_iff_right_op R).1 h79⟩
  simp only [← RingProperty.left_iff_right_op, ← RingProperty.right_iff_left_op] at h
  exact ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.symm⟩

end DartLean
