module

public import DartLean.Slop.RingProperties.P_87.Def
public import DartLean.Slop.RingProperties.P_89.Def
public import DartLean.Slop.RingTheorems.T_13
public import DartLean.Slop.RingTheorems.T_150
public import DartLean.Slop.RingTheorems.T_152
public import DartLean.Slop.RingTheorems.T_153
public import DartLean.Slop.RingTheorems.T_377
public import DartLean.Slop.RingTheorems.T_100002
public import DartLean.Slop.RingTheorems.T_103
public import DartLean.Slop.RingTheorems.T_100628
public import DartLean.Slop.RingTheorems.T_100653
public import DartLean.Slop.RingTheorems.T_100746
public import DartLean.Slop.RingTheorems.T_100471
public import DartLean.Slop.RingTheorems.T_100842

@[expose] public section

universe u

namespace DartLean

/-! # `T_101027` — ACC on left annihilators ∧ right FI-injective ∧ right coherent ⟹ QF

No published source is known; the proof combines standard results.
Write `l`, `r` for one-sided annihilators.
1. Right FI ⟹ right P-injective (`T_160`): `lr(a) = Ra`.
2. Right coherent ⟹ `r(a)` is a finitely generated right ideal (kernel of `R → aR` onto a finitely
   presented module).
3. **FI identity** (`DartLean.BaerFI.exists_mul_of_inf`, mirrored): for right ideals `K`, `L` with `L`
   finitely generated, `l(K ∩ L) = l(K) + l(L)`: for `x ∈ l(K ∩ L)`, `k + ℓ ↦ xℓ` is well defined
   on `K + L` with f.g. image `xL`, hence is left multiplication by some `c`.
4. Every f.g. left ideal `L = Ra₁ + ⋯ + Raₙ` satisfies `lr(L) = L` (induction, steps 1–3 with
   `K = r(Ra₂ + ⋯ + Raₙ)`, `L = r(a₁)`), so ACC on left annihilators is ACC on f.g. left ideals:
   `R` is left Noetherian (`FICoherentQF.isNoetherianRing`).
5. Left Noetherian ∧ right FI ⟹ QF, from rules already in the tree: `J` nilpotent (`T_100109`,
   mirrored), so idempotents lift (`T_150`, `T_153`, `T_152`); with right FI `R` is potent
   (`T_100653`, `T_377`), and left Noetherian makes it orthogonally finite (`T_13`, `T_117`), so
   semiperfect (`T_100002`); then right finite uniform dimension (`T_100628`), right continuous
   (`T_100746`) and QF (`T_100471_mirror`). -/

namespace FICoherentQF

open MulOpposite

section Left

variable {A : Type u} [Ring A]

/-- In a left coherent ring the left annihilator of an element is finitely generated. -/
theorem fg_leftAnn (hcoh : P_87.left A) (a : A) :
    (LinearMap.ker (LinearMap.toSpanSingleton A A a)).FG := by
  have hfp : Module.FinitePresentation A (Ideal.span {a}) :=
    hcoh _ (Submodule.fg_span_singleton a)
  let g : A →ₗ[A] Ideal.span {a} := (LinearMap.toSpanSingleton A A a).codRestrict _
    (fun y => by
      rw [LinearMap.toSpanSingleton_apply, smul_eq_mul]
      exact Ideal.mul_mem_left _ y (Ideal.mem_span_singleton_self a))
  have hsurj : Function.Surjective g := by
    rintro ⟨z, hz⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    exact ⟨c, Subtype.ext (by simp [g, LinearMap.toSpanSingleton_apply])⟩
  have := Module.FinitePresentation.fg_ker g hsurj
  rwa [LinearMap.ker_codRestrict] at this

/-- **`r l (a₁A + ⋯ + aₙA) = a₁A + ⋯ + aₙA`** in a left FI-injective, left coherent ring. -/
theorem exists_eq_sum (hFI : P_108.left A) (hcoh : P_87.left A) :
    ∀ (n : ℕ) (a : Fin n → A) (x : A), (∀ y : A, (∀ i, y * a i = 0) → y * x = 0) →
      ∃ c : Fin n → A, x = ∑ i, a i * c i := by
  have h95 := (P_95_iff A).mp (T_160 hFI)
  intro n
  induction n with
  | zero =>
    intro a x hx
    exact ⟨Fin.elim0, by simpa using hx 1 (fun i => i.elim0)⟩
  | succ n ih =>
    intro a x hx
    set K : Ideal A := ⨅ i : Fin n, LinearMap.ker (LinearMap.toSpanSingleton A A (a i.succ))
      with hKdef
    have hK : ∀ y, y ∈ K ↔ ∀ i : Fin n, y * a i.succ = 0 := by
      intro y
      simp [hKdef, Submodule.mem_iInf, LinearMap.toSpanSingleton_apply]
    set L : Ideal A := LinearMap.ker (LinearMap.toSpanSingleton A A (a 0)) with hLdef
    have hL : ∀ y, y ∈ L ↔ y * a 0 = 0 := by
      intro y
      simp [hLdef, LinearMap.toSpanSingleton_apply]
    obtain ⟨c, hcK, hcL⟩ := DartLean.BaerFI.exists_mul_of_inf hFI (fg_leftAnn hcoh (a 0))
      (T := K) (y := x) (by
      rintro y ⟨hyK, hyL⟩
      refine hx y fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · exact (hL y).mp hyL
      · exact (hK y).mp hyK j)
    obtain ⟨c', hc'⟩ := ih (fun i => a i.succ) c (fun y hy => hcK y ((hK y).mpr hy))
    obtain ⟨d, hd⟩ := h95 (a 0) (x - c) (fun y hy => by
      rw [mul_sub, hcL y ((hL y).mpr hy), sub_self])
    refine ⟨Fin.cons d c', ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← hd, ← hc']
    abel

end Left

variable {R : Type u} [Ring R]

/-- In a right FI-injective, right coherent ring every finitely generated left ideal `L` satisfies
`l r (L) = L`. -/
theorem mem_of_forall (hFI : P_108.right R) (hcoh : P_87.right R) {L : Ideal R} (hL : L.FG)
    {x : R} (hx : ∀ y, (∀ b ∈ L, b * y = 0) → x * y = 0) : x ∈ L := by
  classical
  obtain ⟨s, rfl⟩ := hL
  let g : Fin s.card → R := fun i => (s.equivFin.symm i : R)
  have hgs : ∀ i, g i ∈ s := fun i => (s.equivFin.symm i).property
  obtain ⟨c, hc⟩ := exists_eq_sum (A := Rᵐᵒᵖ) hFI hcoh s.card (fun i => op (g i)) (op x) (by
    intro y hy
    have hy' : ∀ b ∈ Submodule.span R (s : Set R), b * y.unop = 0 := by
      intro b hb
      induction hb using Submodule.span_induction with
      | mem b hb =>
        obtain ⟨i, hi⟩ : ∃ i, g i = b := ⟨s.equivFin ⟨b, hb⟩, by simp [g]⟩
        rw [← hi]
        have := congrArg unop (hy i)
        simpa using this
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [add_mul, h1, h2, add_zero]
      | smul r _ _ h => rw [smul_eq_mul, mul_assoc, h, mul_zero]
    have := hx y.unop hy'
    simpa using congrArg op this)
  have hx' : x = ∑ i, (c i).unop * g i := by
    have := congrArg unop hc
    simpa [Finset.unop_sum] using this
  rw [hx']
  exact sum_mem fun i _ => Ideal.mul_mem_left _ _ (Submodule.subset_span (hgs i))

/-- **ACC on left annihilators ∧ right FI-injective ∧ right coherent ⟹ left Noetherian.** -/
theorem isNoetherianRing (h89 : P_89.left R) (hFI : P_108.right R) (hcoh : P_87.right R) :
    IsNoetherianRing R := by
  rw [isNoetherianRing_iff, isNoetherian_iff_fg_wellFounded]
  refine wellFoundedGT_of_forall_exists_succ_le fun a => ?_
  have hann : ∀ n, ∃ X : Set R, ((a n).val : Set R) = {c : R | ∀ x ∈ X, c * x = 0} := by
    intro n
    exact ⟨{y | ∀ b ∈ (a n).val, b * y = 0}, Set.ext fun c =>
      ⟨fun hc _ hy => hy c hc, fun hc => mem_of_forall hFI hcoh (a n).property hc⟩⟩
  have hmono : ∀ n, ((a n).val : Set R) ⊆ ((a (n + 1)).val : Set R) := fun n _ hx =>
    (a.monotone (Nat.le_succ n)) hx
  obtain ⟨n, hn⟩ := h89 (fun n => ((a n).val : Set R)) hann hmono
  exact ⟨n, fun _ hx => hn hx⟩

/-- **Left Noetherian ∧ right FI-injective ⟹ QF**, assembled from rules already in the tree. -/
theorem P_19_of_P_64_left_of_P_108_right (h64 : P_64.left R) (h108 : P_108.right R) : P_19 R := by
  have h95 : P_95.right R := T_160 (R := Rᵐᵒᵖ) h108
  have h21 : P_21 R := (SymmetricRingProperty.symmetric_iff' R P_21).mpr
    (T_100109 (R := Rᵐᵒᵖ) ⟨(RingProperty.left_iff_right_op R).mp h64, h95⟩)
  have h26 : P_26 R := T_152 (T_153 (Or.inl (T_150 h21).1))
  have h48 : P_48 R := (T_377.mp (T_100653 ⟨h108, h26⟩)).1
  have h39 : P_39 R := T_117 (Or.inl (T_13 h64))
  have h24 : P_24 R := (T_103.mp (T_100002.mp ⟨h48, h39⟩)).2
  have h110 : P_110.right R := T_100746_P_110 ⟨h108, T_100628 ⟨h24, h108⟩⟩
  exact T_100471_mirror ⟨h64, h110, h95⟩

end FICoherentQF

variable {R : Type u} [Ring R]

/-- **T_101027**: ACC on left annihilators ∧ right FI-injective ∧ right coherent ⟹ quasi-Frobenius. -/
@[dart_ring_theorem]
theorem T_101027 : P_89.left R ∧ P_108.right R ∧ P_87.right R → P_19 R :=
  fun ⟨h89, h108, h87⟩ => FICoherentQF.P_19_of_P_64_left_of_P_108_right
    (FICoherentQF.isNoetherianRing h89 h108 h87) h108

/-- Mirror of `T_101027`: ACC on right annihilators ∧ left FI-injective ∧ left coherent ⟹
quasi-Frobenius. -/
theorem T_101027_mirror : P_89.right R ∧ P_108.left R ∧ P_87.left R → P_19 R :=
  fun ⟨h89, h108, h87⟩ => (SymmetricRingProperty.symmetric_iff' R P_19).mpr
    (T_101027 (R := Rᵐᵒᵖ) ⟨h89, (RingProperty.left_iff_right_op R).mp h108,
      (RingProperty.left_iff_right_op R).mp h87⟩)

end DartLean
