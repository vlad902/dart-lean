module

public import DartLean.Slop.Regular.FIRegularUnitRegular
public import DartLean.Slop.Regular.StableRange
public import DartLean.Slop.RingTheorems.T_48

@[expose] public section

universe u

open MulOpposite

namespace DartLean

/-! # A semiregular ring that is FI-injective on both sides has unit-regular `R ⧸ J(R)`

Engine of `T_100618` (a rule DaRT does not state).  Left-handed throughout (`Ideal R` = left ideals, left-linear maps are right
multiplications).  Write `Q = R ⧸ J(R)` (von Neumann regular) and `π : R → Q`.

The proof runs the argument of `FIRegularUnitRegular` in `Q`, while FI-injectivity is
only available in `R`; idempotent lifting (`LiftRad`) transports between the two.

1. **Lifting** (`lift_corner`): an idempotent of `Q` under `π f` lifts to an idempotent of
   `f R f` (corner-unit argument, Lam, *A First Course in Noncommutative Rings*, (21.24)).
2. **(N1) in `Q`** (`eq_zero_of_orthogonal_family_quot`): a countable orthogonal family of
   idempotents of `Q` lifts to an orthogonal family of `R` (Lam (21.25)), embeddings lift
   (Lam (21.21)), and (N1) in `R` applies.  Hence the iteration works in `Q`.
3. **Injectivity lifts** (`eq_zero_of_mul_eq_zero_of_lift`): for an idempotent `U` of `R`, if right
   multiplication by `s̄` is injective on `Q Ū`, then right multiplication by `s` is injective on
   `R U`.
4. **Comparability** (`isoIdemElem_one_sub_of_disjoint`): for orthogonal lifted idempotents
   `c`, `d`, a maximal partial isomorphism `G` from `R c` to `R d` extends (left FI) to right
   multiplications `t`, `u`; `dom G ⊆ l(s)` with `s = t u - c`.  In `Q` the kernel of `s̄` on
   `Q c̄` is `Q k̄` with `k̄ ≅ k̄'`, and the leftovers `c̄ - k̄`, `d̄ - k̄'` have no nonzero
   isomorphic cyclic submodules: such a pair would lift (1–3) to a strict extension of `G`.
5. **Cancellation** (`isoIdemElem_one_sub`) and unit-regularity (`isUnitRegular_quot`), as in
   `FIRegularUnitRegular`. Then stable range 1 and cleanness descend from `Q` (`p27_and_p52`). -/

namespace FISemiregular

variable {R : Type u} [Ring R]

local notation "J" => Ring.jacobson R
local notation "π" => Ideal.Quotient.mk (Ring.jacobson R)

/-! ## Corner units and lifting into corners -/

section Lift

/-- A corner element congruent to the corner identity modulo `J` is a corner unit. -/
theorem corner_inv {g q : R} (hg : IsIdempotentElem g) (hgq : g * q = q) (hqg : q * g = q)
    (h : q - g ∈ J) : ∃ z : R, g * z = z ∧ z * g = z ∧ q * z = g ∧ z * q = g := by
  obtain ⟨b, h1, h2, h3, h4⟩ := exists_corner_inv_sub_of_mem_jacobson hg (a := g - q)
    (by rw [mul_sub, hg.eq, hgq]) (by rw [sub_mul, hg.eq, hqg])
    (by have := (Ring.jacobson R).neg_mem h; rwa [neg_sub] at this)
  simp only [sub_sub_cancel] at h3 h4
  exact ⟨b, h1, h2, h3, h4⟩

/-- `π z` for a corner inverse `z` of `q ≡ g`. -/
theorem π_corner_inv {g q z : R} (hgz : g * z = z) (hqz : q * z = g) (h : q - g ∈ J) :
    π z = π g := by
  have hq : π q = π g := Ideal.Quotient.eq.mpr h
  calc π z = π (g * z) := by rw [hgz]
    _ = π q * π z := by rw [map_mul, hq]
    _ = π g := by rw [← map_mul, hqz]

/-- **Lifting into a corner** (Lam (21.24)): if idempotents lift modulo `J`, an idempotent
`x̄ ∈ π f · Q · π f` lifts to an idempotent of `f R f`. -/
theorem lift_corner (hlift : P50.LiftRad R) {f : R} (hf : IsIdempotentElem f)
    {x : R ⧸ Ring.jacobson R} (hx : IsIdempotentElem x) (hfx : π f * x = x) (hxf : x * π f = x) :
    ∃ h : R, IsIdempotentElem h ∧ f * h = h ∧ h * f = h ∧ π h = x := by
  obtain ⟨x₀, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨E, hE, hEx⟩ := hlift x₀ hx
  have hEq : π (E * f * E) - π E = 0 := by
    rw [map_mul, map_mul, hEx, hxf, hx.eq, sub_self]
  obtain ⟨z, hEz, hzE, hqz, hzq⟩ := corner_inv (q := E * f * E) hE
    (by rw [← mul_assoc, ← mul_assoc, hE.eq]) (by rw [mul_assoc, hE.eq])
    (by rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem] at hEq; exact hEq)
  have hπz : π z = π E := π_corner_inv hEz hqz
    (by rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]; exact hEq)
  refine ⟨f * E * z * E * f, ?_, ?_, ?_, ?_⟩
  · change f * E * z * E * f * (f * E * z * E * f) = f * E * z * E * f
    calc f * E * z * E * f * (f * E * z * E * f)
        = f * E * z * (E * f * E) * z * E * f := by
          rw [show f * E * z * E * f * (f * E * z * E * f) =
            f * E * z * (E * (f * f) * E) * z * E * f by noncomm_ring, hf.eq]
      _ = f * E * (z * (E * f * E)) * z * E * f := by noncomm_ring
      _ = f * E * z * E * f := by rw [hzq, mul_assoc f E E, hE.eq]
  · rw [show f * (f * E * z * E * f) = (f * f) * E * z * E * f by noncomm_ring, hf.eq]
  · rw [mul_assoc, hf.eq]
  · simp only [map_mul, hπz, hEx, hfx, hx.eq, hxf]

end Lift

/-! ## (N1) and the iteration in `R ⧸ J` -/

section N1

/-- One step of the orthogonal lifting: given an idempotent `s` lifting `e₀ + ⋯ + e_{n-1}`,
lift `eₙ` into the corner `(1 - s) R (1 - s)`. -/
theorem lift_step (hlift : P50.LiftRad R) {e : ℕ → R ⧸ Ring.jacobson R}
    (hidem : ∀ n, IsIdempotentElem (e n)) (horth : ∀ m n, m ≠ n → e m * e n = 0) (n : ℕ) (s : R)
    (hs : IsIdempotentElem s)
    (hπs : π s = ∑ i ∈ Finset.range n, e i) :
    ∃ h : R, IsIdempotentElem h ∧ (1 - s) * h = h ∧ h * (1 - s) = h ∧ π h = e n := by
  have h1 : (∑ i ∈ Finset.range n, e i) * e n = 0 := by
    rw [Finset.sum_mul]
    exact Finset.sum_eq_zero fun i hi => horth i n (by simp at hi; omega)
  have h2 : e n * (∑ i ∈ Finset.range n, e i) = 0 := by
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun i hi => horth n i (by simp at hi; omega)
  exact lift_corner hlift hs.one_sub (hidem n)
    (by rw [map_sub, map_one, hπs, sub_mul, one_mul, h1, sub_zero])
    (by rw [map_sub, map_one, hπs, mul_sub, mul_one, h2, sub_zero])

/-- The partial sums `S n = E₀ + ⋯ + E_{n-1}` of an orthogonal lift. -/
noncomputable def liftSum (hlift : P50.LiftRad R) {e : ℕ → R ⧸ Ring.jacobson R}
    (hidem : ∀ n, IsIdempotentElem (e n)) (horth : ∀ m n, m ≠ n → e m * e n = 0) : (n : ℕ) →
    {s : R // IsIdempotentElem s ∧ π s = ∑ i ∈ Finset.range n, e i}
  | 0 => ⟨0, IsIdempotentElem.zero, by simp⟩
  | n + 1 =>
    let s := liftSum hlift hidem horth n
    let h := Classical.choose (lift_step hlift hidem horth n s.val s.property.1 s.property.2)
    have hh := Classical.choose_spec (lift_step hlift hidem horth n s.val s.property.1 s.property.2)
    have hsh : s.val * h = 0 := by
      have := hh.2.1
      rw [sub_mul, one_mul, sub_eq_self] at this
      exact this
    have hhs : h * s.val = 0 := by
      have := hh.2.2.1
      rw [mul_sub, mul_one, sub_eq_self] at this
      exact this
    ⟨s.val + h, by
      change (s.val + h) * (s.val + h) = s.val + h
      rw [add_mul, mul_add, mul_add, s.property.1.eq, hh.1.eq, hsh, hhs]; abel, by
      rw [map_add, s.property.2, hh.2.2.2, Finset.sum_range_succ]⟩

/-- The lifted orthogonal idempotents `Eₙ = S (n+1) - S n`. -/
noncomputable def liftFam (hlift : P50.LiftRad R) {e : ℕ → R ⧸ Ring.jacobson R}
    (hidem : ∀ n, IsIdempotentElem (e n)) (horth : ∀ m n, m ≠ n → e m * e n = 0) (n : ℕ) : R :=
  (liftSum hlift hidem horth (n + 1)).val - (liftSum hlift hidem horth n).val

theorem liftSum_succ (hlift : P50.LiftRad R) {e : ℕ → R ⧸ Ring.jacobson R}
    (hidem : ∀ n, IsIdempotentElem (e n)) (horth : ∀ m n, m ≠ n → e m * e n = 0) (n : ℕ) :
    (liftSum hlift hidem horth (n + 1)).val =
      (liftSum hlift hidem horth n).val + liftFam hlift hidem horth n := by
  rw [liftFam]; abel

theorem liftFam_spec (hlift : P50.LiftRad R) {e : ℕ → R ⧸ Ring.jacobson R}
    (hidem : ∀ n, IsIdempotentElem (e n)) (horth : ∀ m n, m ≠ n → e m * e n = 0) (n : ℕ) :
    IsIdempotentElem (liftFam hlift hidem horth n) ∧
      (liftSum hlift hidem horth n).val * liftFam hlift hidem horth n = 0 ∧
      liftFam hlift hidem horth n * (liftSum hlift hidem horth n).val = 0 ∧
      π (liftFam hlift hidem horth n) = e n := by
  have hfam : liftFam hlift hidem horth n = Classical.choose
      (lift_step hlift hidem horth n (liftSum hlift hidem horth n).val
        (liftSum hlift hidem horth n).property.1 (liftSum hlift hidem horth n).property.2) := by
    rw [liftFam, liftSum]; exact add_sub_cancel_left _ _
  have hh := Classical.choose_spec (lift_step hlift hidem horth n
    (liftSum hlift hidem horth n).val (liftSum hlift hidem horth n).property.1
    (liftSum hlift hidem horth n).property.2)
  rw [hfam]
  refine ⟨hh.1, ?_, ?_, hh.2.2.2⟩
  · have := hh.2.1
    rw [sub_mul, one_mul, sub_eq_self] at this
    exact this
  · have := hh.2.2.1
    rw [mul_sub, mul_one, sub_eq_self] at this
    exact this

theorem liftFam_below (hlift : P50.LiftRad R) {e : ℕ → R ⧸ Ring.jacobson R}
    (hidem : ∀ n, IsIdempotentElem (e n)) (horth : ∀ m n, m ≠ n → e m * e n = 0) (m : ℕ) :
    ∀ n, m < n →
    liftFam hlift hidem horth m * (liftSum hlift hidem horth n).val =
      liftFam hlift hidem horth m ∧
    (liftSum hlift hidem horth n).val * liftFam hlift hidem horth m =
      liftFam hlift hidem horth m := by
  intro n hmn
  induction n, hmn using Nat.le_induction with
  | base =>
    obtain ⟨hE, h1, h2, -⟩ := liftFam_spec hlift hidem horth m
    rw [liftSum_succ, mul_add, add_mul, h2, h1, hE.eq, zero_add]
    exact ⟨rfl, rfl⟩
  | succ n hmn ih =>
    obtain ⟨-, h1, h2, -⟩ := liftFam_spec hlift hidem horth n
    rw [liftSum_succ, mul_add, add_mul, ih.1, ih.2]
    constructor
    · rw [← ih.1, mul_assoc, h1, mul_zero, add_zero]
    · rw [← ih.2, ← mul_assoc, h2, zero_mul, add_zero]

theorem liftFam_orth (hlift : P50.LiftRad R) {e : ℕ → R ⧸ Ring.jacobson R}
    (hidem : ∀ n, IsIdempotentElem (e n)) (horth : ∀ m n, m ≠ n → e m * e n = 0) {m n : ℕ}
    (hmn : m ≠ n) :
    liftFam hlift hidem horth m * liftFam hlift hidem horth n = 0 := by
  rcases lt_or_gt_of_ne hmn with h | h
  · obtain ⟨-, h1, -, -⟩ := liftFam_spec hlift hidem horth n
    rw [← (liftFam_below hlift hidem horth m n h).1, mul_assoc, h1, mul_zero]
  · obtain ⟨-, -, h2, -⟩ := liftFam_spec hlift hidem horth m
    rw [← (liftFam_below hlift hidem horth n m h).2, ← mul_assoc, h2, zero_mul]

/-- **(N1) in `R ⧸ J`**: in a ring FI-injective on both sides in which idempotents lift modulo
`J`, an orthogonal sequence of idempotents `ē₀, ē₁, …` of `R ⧸ J` with `R̄ ē₀ ≲ R̄ ēₙ₊₁` for all
`n` has `ē₀ = 0`. -/
theorem eq_zero_of_orthogonal_family_quot (hlift : P50.LiftRad R) {e : ℕ → R ⧸ Ring.jacobson R}
    (hidem : ∀ n, IsIdempotentElem (e n)) (horth : ∀ m n, m ≠ n → e m * e n = 0)
    (hL : P_108.left R) (hR : P_108.right R)
    {a b : ℕ → R ⧸ Ring.jacobson R} (hb1 : ∀ n, e (n + 1) * b n = b n)
    (hb2 : ∀ n, b n * e 0 = b n) (hab : ∀ n, a n * b n = e 0) : e 0 = 0 := by
  set E := liftFam hlift hidem horth with hEdef
  have hE : ∀ n, IsIdempotentElem (E n) := fun n => (liftFam_spec hlift hidem horth n).1
  have hπE : ∀ n, π (E n) = e n := fun n => (liftFam_spec hlift hidem horth n).2.2.2
  have hemb : ∀ n, ∃ a' b' : R, E (n + 1) * b' = b' ∧ b' * E 0 = b' ∧ a' * b' = E 0 := by
    intro n
    obtain ⟨B, hB⟩ := Ideal.Quotient.mk_surjective (b n)
    obtain ⟨A, hA⟩ := Ideal.Quotient.mk_surjective (a n)
    set b' := E (n + 1) * B * E 0
    set q := E 0 * A * E (n + 1) * b'
    have hq : q - E 0 ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
      simp only [q, b', map_mul, hπE, hA, hB]
      rw [show e 0 * a n * e (n + 1) * (e (n + 1) * b n * e 0) =
          e 0 * a n * ((e (n + 1) * e (n + 1)) * b n) * e 0 by noncomm_ring, (hidem _).eq,
        hb1, mul_assoc (e 0 * a n) (b n) (e 0), hb2, mul_assoc, hab, (hidem 0).eq, sub_self]
    obtain ⟨z, -, -, -, hzq⟩ := corner_inv (hE 0)
      (by simp only [q, ← mul_assoc, (hE 0).eq])
      (by simp only [q, b', mul_assoc, (hE 0).eq]) hq
    refine ⟨z * (E 0 * A * E (n + 1)), b', ?_, ?_, ?_⟩
    · simp only [b', ← mul_assoc, (hE (n + 1)).eq]
    · simp only [b', mul_assoc, (hE 0).eq]
    · rw [mul_assoc]; exact hzq
  choose a' b' hb1' hb2' hab' using hemb
  have h0 := FIRegularUnitRegular.eq_zero_of_orthogonal_family (e := E) hL hR
    (fun m n hmn => liftFam_orth hlift hidem horth hmn) hb1' hb2' hab'
  rw [← hπE 0, h0, map_zero]

open FIRegularUnitRegular in
/-- **The iteration lemma in `R ⧸ J`** (`FIRegularUnitRegular.eq_zero_of_strongly_orthogonal`, with (N1)
supplied by `eq_zero_of_orthogonal_family_quot`). -/
theorem eq_zero_of_strongly_orthogonal_quot (hlift : P50.LiftRad R) (hL : P_108.left R)
    (hR : P_108.right R) {c d : R ⧸ Ring.jacobson R} (hc : IsIdempotentElem c)
    (hd : IsIdempotentElem d) (hcd : ∀ r, c * r * d = 0) (hdc : ∀ r, d * r * c = 0)
    (hiso : IsoIdemElem (1 - c) (1 - d)) : c = 0 := by
  have h0 : Inv c d 1 c := ⟨IsIdempotentElem.one, hc, one_mul c, mul_one c, one_mul d,
    mul_one d, hcd, hdc, hiso, IsoIdemElem.refl hc⟩
  set e : ℕ → R ⧸ Ring.jacobson R := fun n => (seq hc hd h0 n).val.2 with he
  have hidem : ∀ n, IsIdempotentElem (e n) := fun n => (seq hc hd h0 n).property.2.1
  have hcorner : ∀ n, ∃ x y : R ⧸ Ring.jacobson R, e (n + 1) * x = x ∧ x * c = x ∧ y * x = c := by
    intro n
    obtain ⟨x, y, h1, h2, -, -, -, h6⟩ :=
      IsoIdemElem.exists_corner (seq hc hd h0 (n + 1)).property.2.1 hc
        (seq hc hd h0 (n + 1)).property.2.2.2.2.2.2.2.2.2
    exact ⟨x, y, h1, h2, h6⟩
  choose b a hb1 hb2 hab using hcorner
  exact eq_zero_of_orthogonal_family_quot hlift hidem (fun m n hmn => seq_orth hc hd h0 hmn)
    hL hR hb1 hb2 hab

end N1

/-! ## Injectivity on a lifted summand -/

section LiftedInjectivity

/-- Injectivity lifts to a lifted summand (mirrored).  Let `R ⧸ J` be regular, `U` an idempotent of
`R`, and `s ∈ R`.  If right multiplication by `s̄` is injective on `(R ⧸ J) Ū`, then right
multiplication by `s` is injective on `R U`: regularity gives `w̄` with `Ū s̄ w̄ Ū = Ū`, so
`U s w` is a unit of the corner `U R U`. -/
theorem eq_zero_of_mul_eq_zero_of_lift (hreg : IsVonNeumannRegular (R ⧸ Ring.jacobson R))
    {U s : R} (hU : IsIdempotentElem U)
    (h : ∀ y : R ⧸ Ring.jacobson R, y * π U = y → y * π s = 0 → y = 0) :
    ∀ y : R, y * U = y → y * s = 0 → y = 0 := by
  obtain ⟨v, hv⟩ := hreg (π U * π s)
  have hU' : π U * π U = π U := by rw [← map_mul, hU.eq]
  have key : π U * π s * v * π U = π U := by
    have h1 := h (π U * π s * v * π U - π U)
      (by rw [sub_mul, mul_assoc (π U * π s * v) (π U) (π U), hU'])
      (by
        rw [sub_mul, show π U * π s * v * π U * π s = π U * π s * v * (π U * π s) by
          noncomm_ring, ← hv, sub_self])
    exact sub_eq_zero.mp h1
  obtain ⟨V₀, rfl⟩ := Ideal.Quotient.mk_surjective v
  obtain ⟨z, -, -, hqz, -⟩ := corner_inv (q := U * s * (V₀ * U)) hU
    (by simp only [← mul_assoc, hU.eq]) (by simp only [mul_assoc, hU.eq])
    (by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_mul, map_mul,
        ← mul_assoc, key, sub_self])
  intro y hyU hys
  calc y = y * U := hyU.symm
    _ = y * (U * s * (V₀ * U) * z) := by rw [hqz]
    _ = (y * U) * s * (V₀ * U) * z := by noncomm_ring
    _ = 0 := by rw [hyU, hys, zero_mul, zero_mul]

end LiftedInjectivity

/-! ## Comparability in `R ⧸ J` -/

section Comparability

open FIRegularUnitRegular InternalCancellation

/-- In a regular ring, left ideals `S p`, `S q` (idempotents) with `S p ∩ S q = 0` are generated by
**orthogonal** idempotents `c`, `d` (`S c = S p`, `S d = S q`): decompose an idempotent generator
of `S p ⊕ S q`. -/
theorem exists_orthogonal_gens {S : Type u} [Ring S] (hreg : IsVonNeumannRegular S) {p q : S}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hdisj : ∀ x : S, x * p = x → x * q = x → x = 0) :
    ∃ c d : S, IsIdempotentElem c ∧ IsIdempotentElem d ∧ c * d = 0 ∧ d * c = 0 ∧
      c * p = c ∧ p * c = p ∧ d * q = d ∧ q * d = q := by
  obtain ⟨e, he, hspan⟩ := exists_isIdempotentElem_span_eq_of_fg hreg
    ((Ideal.span {p} : Ideal S) ⊔ Ideal.span {q})
    ((Submodule.fg_span_singleton p).sup (Submodule.fg_span_singleton q))
  have hmem : ∀ x, x ∈ (Ideal.span {p} : Ideal S) ⊔ Ideal.span {q} → x * e = x := by
    intro x hx
    rw [hspan] at hx
    exact (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp hx
  have hp' : ∀ x, x ∈ (Ideal.span {p} : Ideal S) ↔ x * p = x := fun x =>
    TauCeti.mem_span_singleton_iff_mul_eq_self hp
  have hq' : ∀ x, x ∈ (Ideal.span {q} : Ideal S) ↔ x * q = x := fun x =>
    TauCeti.mem_span_singleton_iff_mul_eq_self hq
  have heI : e ∈ (Ideal.span {p} : Ideal S) ⊔ Ideal.span {q} := by
    rw [hspan]; exact Ideal.mem_span_singleton_self e
  obtain ⟨α, hα, β, hβ, hαβ⟩ := Submodule.mem_sup.mp heI
  have hαp : α * p = α := (hp' α).mp hα
  have hβq : β * q = β := (hq' β).mp hβ
  -- if `x ∈ S p` and `x = y` with `y ∈ S q` then `x = 0`
  have key : ∀ x y, x * p = x → y * q = y → x = y → x = 0 := by
    intro x y hx hy hxy
    exact hdisj x hx (by rw [hxy] at hx ⊢; exact hy)
  have hαe : α * α + α * β = α := by
    rw [← mul_add, hαβ]; exact hmem α (Submodule.mem_sup_left hα)
  have hβe : β * α + β * β = β := by
    rw [← mul_add, hαβ]; exact hmem β (Submodule.mem_sup_right hβ)
  have h1 : α - α * α = 0 := key _ (α * β)
    (by rw [sub_mul, mul_assoc, hαp]) (by rw [mul_assoc, hβq])
    (sub_eq_of_eq_add' hαe.symm)
  have h2 : β * α = 0 := key _ (β - β * β)
    (by rw [mul_assoc, hαp]) (by rw [sub_mul, mul_assoc, hβq])
    (eq_sub_of_add_eq hβe)
  have hαα : α * α = α := (sub_eq_zero.mp h1).symm
  have hββ : β * β = β := by rw [h2, zero_add] at hβe; exact hβe
  have hαβ0 : α * β = 0 := by rw [hαα, add_eq_left] at hαe; exact hαe
  have hpe : p * α + p * β = p := by
    rw [← mul_add, hαβ]; exact hmem p (Submodule.mem_sup_left (Ideal.mem_span_singleton_self p))
  have hqe : q * α + q * β = q := by
    rw [← mul_add, hαβ]; exact hmem q (Submodule.mem_sup_right (Ideal.mem_span_singleton_self q))
  have h3 : p - p * α = 0 := key _ (p * β)
    (by rw [sub_mul, hp.eq, mul_assoc, hαp]) (by rw [mul_assoc, hβq])
    (sub_eq_of_eq_add' hpe.symm)
  have h4 : q * α = 0 := key _ (q - q * β)
    (by rw [mul_assoc, hαp]) (by rw [sub_mul, hq.eq, mul_assoc, hβq])
    (eq_sub_of_add_eq hqe)
  refine ⟨α, β, hαα, hββ, hαβ0, h2, hαp, (sub_eq_zero.mp h3).symm, hβq, ?_⟩
  rw [h4, zero_add] at hqe; exact hqe

/-- The hypothesis of `eq_zero_of_mul_eq_zero_of_lift` for an idempotent below a leftover `c - k`,
where `R k` is the kernel of right multiplication by `s` on `R c`. -/
theorem lemmaL_hyp {S : Type u} [Ring S] {c k s u : S} (hc : IsIdempotentElem c)
    (hkc : k * c = k) (hkmax : ∀ x, x * c = x → x * s = 0 → x * k = x) (hu : u * (c - k) = u) :
    ∀ y, y * u = y → y * s = 0 → y = 0 := by
  intro y hyu hys
  have hyp : y * (c - k) = y := by rw [← hyu, mul_assoc, hu]
  have hyc : y * c = y := by rw [← hyp, mul_assoc, sub_mul, hc.eq, hkc]
  have hyk := hkmax y hyc hys
  rw [← hyp, mul_sub, hyc, hyk, sub_self]

/-- In a regular ring, a nonzero `x ∈ P₀ S Q₀` gives equivalent idempotents `x y ≤ P₀` and
`y x ≤ Q₀` with `x y x = x`. -/
theorem regular_pair {S : Type u} [Ring S] (hreg : IsVonNeumannRegular S) {P₀ Q₀ x : S}
    (hP : IsIdempotentElem P₀) (hQ : IsIdempotentElem Q₀) (hPx : P₀ * x = x)
    (hxQ : x * Q₀ = x) :
    ∃ y : S, x * y * x = x ∧ IsIdempotentElem (x * y) ∧ IsIdempotentElem (y * x) ∧
      x * y * P₀ = x * y ∧ P₀ * (x * y) = x * y ∧ y * x * Q₀ = y * x ∧ Q₀ * (y * x) = y * x := by
  obtain ⟨v, hv⟩ := hreg x
  have hxyx : x * (Q₀ * v * P₀) * x = x := by
    rw [show x * (Q₀ * v * P₀) * x = (x * Q₀) * v * (P₀ * x) by noncomm_ring, hxQ, hPx, ← hv]
  refine ⟨Q₀ * v * P₀, hxyx, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change x * (Q₀ * v * P₀) * (x * (Q₀ * v * P₀)) = x * (Q₀ * v * P₀)
    rw [← mul_assoc, hxyx]
  · change Q₀ * v * P₀ * x * (Q₀ * v * P₀ * x) = Q₀ * v * P₀ * x
    rw [show Q₀ * v * P₀ * x * (Q₀ * v * P₀ * x) = Q₀ * v * P₀ * (x * (Q₀ * v * P₀) * x) by
      noncomm_ring, hxyx]
  · simp only [mul_assoc, hP.eq]
  · rw [← mul_assoc, hPx]
  · simp only [mul_assoc, hxQ]
  · simp only [← mul_assoc, hQ.eq]

/-- Lift a pair of equivalent idempotents `x̄ ȳ ≤ π f₁` and `ȳ x̄ ≤ π f₂` of `R ⧸ J` to equivalent
idempotents of the corners `f₁ R f₁` and `f₂ R f₂` (Lam (21.21), (21.24)). -/
theorem lift_pair (hlift : P50.LiftRad R) {f₁ f₂ : R} (hf₁ : IsIdempotentElem f₁)
    (hf₂ : IsIdempotentElem f₂) {x y : R ⧸ Ring.jacobson R} (hxyx : x * y * x = x)
    (h1 : π f₁ * (x * y) = x * y) (h1' : x * y * π f₁ = x * y)
    (h2 : π f₂ * (y * x) = y * x) (h2' : y * x * π f₂ = y * x) :
    ∃ U V : R, IsIdempotentElem U ∧ IsIdempotentElem V ∧ f₁ * U = U ∧ U * f₁ = U ∧
      f₂ * V = V ∧ V * f₂ = V ∧ π U = x * y ∧ π V = y * x ∧ IsoIdemElem U V := by
  have hxy : IsIdempotentElem (x * y) := by
    change x * y * (x * y) = x * y; rw [← mul_assoc, hxyx]
  have hyx : IsIdempotentElem (y * x) := by
    change y * x * (y * x) = y * x; rw [mul_assoc, ← mul_assoc x, hxyx]
  obtain ⟨U, hU, hfU, hUf, hπU⟩ := lift_corner hlift hf₁ hxy h1 h1'
  obtain ⟨V, hV, hfV, hVf, hπV⟩ := lift_corner hlift hf₂ hyx h2 h2'
  obtain ⟨X, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨Y, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hr : ∀ r, π X * (π Y * (π X * r)) = π X * r := fun r => by
    rw [← mul_assoc, ← mul_assoc, hxyx]
  have hr' : π X * (π Y * π X) = π X := by rw [← mul_assoc, hxyx]
  refine ⟨U, V, hU, hV, hfU, hUf, hfV, hVf, hπU, hπV, ?_⟩
  refine IsoIdemElem.of_sub_mem_jacobson (a := U * X * V) (b := V * Y * U) hU hV
    (by simp only [← mul_assoc, hU.eq]) (by simp only [mul_assoc, hV.eq])
    (by simp only [← mul_assoc, hV.eq]) (by simp only [mul_assoc, hU.eq]) ?_ ?_
  · rw [← Ideal.Quotient.eq_zero_iff_mem]
    simp only [map_sub, map_mul, hπU, hπV, mul_assoc, hr, sub_self]
  · rw [← Ideal.Quotient.eq_zero_iff_mem]
    simp only [map_sub, map_mul, hπU, hπV, mul_assoc, hr', sub_self]

/-- **Comparability + iteration in `R ⧸ J`**.  Let `R`
be FI-injective on both sides with idempotents lifting modulo `J` and `R ⧸ J` regular.  Then
equivalent idempotents `e ~ f` of `R ⧸ J` with `R̄(1-e) ∩ R̄(1-f) = 0` have equivalent
complements. -/
theorem isoIdemElem_one_sub_of_disjoint (hlift : P50.LiftRad R)
    (hreg : IsVonNeumannRegular (R ⧸ Ring.jacobson R)) (hL : P_108.left R) (hR : P_108.right R)
    {e f : R ⧸ Ring.jacobson R} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hef : IsoIdemElem e f)
    (hdisj : ∀ x, x * (1 - e) = x → x * (1 - f) = x → x = 0) :
    IsoIdemElem (1 - e) (1 - f) := by
  set p := 1 - e with hpdef
  set q := 1 - f with hqdef
  have hp : IsIdempotentElem p := he.one_sub
  have hq : IsIdempotentElem q := hf.one_sub
  -- orthogonal generators `c̄`, `d̄` of `R̄ p`, `R̄ q`, lifted to orthogonal `c`, `d`
  obtain ⟨c₁, d₁, hc₁, hd₁, hcd₁, hdc₁, hc₁p, hpc₁, hd₁q, hqd₁⟩ :=
    exists_orthogonal_gens hreg hp hq hdisj
  obtain ⟨c, hc, -, -, hπc⟩ := lift_corner hlift IsIdempotentElem.one hc₁
    (by rw [map_one, one_mul]) (by rw [map_one, mul_one])
  obtain ⟨d, hd, hcd', hdc', hπd⟩ := lift_corner hlift hc.one_sub hd₁
    (by rw [map_sub, map_one, hπc, sub_mul, one_mul, hcd₁, sub_zero])
    (by rw [map_sub, map_one, hπc, mul_sub, mul_one, hdc₁, sub_zero])
  have hcd : c * d = 0 := by
    rw [sub_mul, one_mul, sub_eq_self] at hcd'; exact hcd'
  have hdc : d * c = 0 := by
    rw [mul_sub, mul_one, sub_eq_self] at hdc'; exact hdc'
  have hdisjR : ∀ x : R, x * c = x → x * d = x → x = 0 := by
    intro x hxc hxd
    rw [← hxc, ← hxd, mul_assoc, hdc, mul_zero]
  -- a maximal partial isomorphism from `R c` to `R d`, extended by left FI
  have memp : ∀ x, x ∈ (Ideal.span {c} : Ideal R) ↔ x * c = x := fun x =>
    TauCeti.mem_span_singleton_iff_mul_eq_self hc
  have memq : ∀ x, x ∈ (Ideal.span {d} : Ideal R) ↔ x * d = x := fun x =>
    TauCeti.mem_span_singleton_iff_mul_eq_self hd
  obtain ⟨G, hmax⟩ :=
    exists_maximal_isPartialIso (Ideal.span {c} : Submodule R R) (Ideal.span {d})
  have hGp : ∀ z ∈ G, z.1 * c = z.1 := fun z hz => (memp _).1 (hmax.1.le_prod hz).1
  have hGq : ∀ z ∈ G, z.2 * d = z.2 := fun z hz => (memq _).1 (hmax.1.le_prod hz).2
  have hΓ : Disjoint (G.map (LinearMap.fst R R R - LinearMap.snd R R R))
      (Ideal.span {d} : Ideal R) := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨z, hz, rfl⟩ hzq
    simp only [LinearMap.sub_apply, LinearMap.fst_apply, LinearMap.snd_apply] at hzq ⊢
    have h1 : (z.1 - z.2) * d = z.1 - z.2 := (memq _).1 hzq
    have h2 : z.1 * d = z.1 := by
      rw [sub_mul, hGq z hz] at h1
      simpa using h1
    have h3 : z.1 = 0 := hdisjR _ (hGp z hz) h2
    rw [h3, hmax.1.fst z hz h3, sub_zero]
  obtain ⟨c₂, hc₂Γ, hc₂q⟩ :=
    FIInjective.exists_mul_of_disjoint hL hΓ (Submodule.fg_span_singleton d)
  have hΓ' : Disjoint (G.map (LinearMap.snd R R R - LinearMap.fst R R R))
      (Ideal.span {c} : Ideal R) := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨z, hz, rfl⟩ hzp
    simp only [LinearMap.sub_apply, LinearMap.fst_apply, LinearMap.snd_apply] at hzp ⊢
    have h1 : (z.2 - z.1) * c = z.2 - z.1 := (memp _).1 hzp
    have h2 : z.2 * c = z.2 := by
      rw [sub_mul, hGp z hz] at h1
      simpa using h1
    have h3 : z.2 = 0 := hdisjR _ h2 (hGq z hz)
    rw [h3, hmax.1.snd z hz h3, sub_zero]
  obtain ⟨c₃, hc₃Γ, hc₃p⟩ :=
    FIInjective.exists_mul_of_disjoint hL hΓ' (Submodule.fg_span_singleton c)
  set t := c * c₂ * d with htdef
  set u := d * c₃ * c with hudef
  have ht : ∀ z ∈ G, z.1 * t = z.2 := by
    intro z hz
    have h1 : (z.1 - z.2) * c₂ = 0 := hc₂Γ _ ⟨z, hz, rfl⟩
    have h2 : z.2 * c₂ = z.2 := hc₂q _ ((memq _).2 (hGq z hz))
    have h3 : z.1 * c₂ = z.2 := by rw [sub_mul, h2, sub_eq_zero] at h1; exact h1
    rw [htdef, ← mul_assoc, ← mul_assoc, hGp z hz, h3, hGq z hz]
  have hu : ∀ z ∈ G, z.2 * u = z.1 := by
    intro z hz
    have h1 : (z.2 - z.1) * c₃ = 0 := hc₃Γ _ ⟨z, hz, rfl⟩
    have h2 : z.1 * c₃ = z.1 := hc₃p _ ((memp _).2 (hGp z hz))
    have h3 : z.2 * c₃ = z.1 := by rw [sub_mul, h2, sub_eq_zero] at h1; exact h1
    rw [hudef, ← mul_assoc, ← mul_assoc, hGq z hz, h3, hGp z hz]
  have hct : c * t = t := by rw [htdef, ← mul_assoc, ← mul_assoc, hc.eq]
  have htd : t * d = t := by rw [htdef, mul_assoc, hd.eq]
  have hdu : d * u = u := by rw [hudef, ← mul_assoc, ← mul_assoc, hd.eq]
  have huc : u * c = u := by rw [hudef, mul_assoc, hc.eq]
  clear_value t u
  set s₁ := t * u - c with hs₁
  set s₂ := u * t - d with hs₂
  have hdomG : ∀ x ∈ dom G, x * s₁ = 0 := by
    intro x hx
    obtain ⟨y, hy⟩ := mem_dom.mp hx
    have := ht _ hy
    have h2 := hu _ hy
    simp only at this h2
    rw [hs₁, mul_sub, ← mul_assoc, this, h2, hGp _ hy, sub_self]
  have hcodG : ∀ y ∈ cod G, y * s₂ = 0 := by
    intro y hy
    obtain ⟨x, hx⟩ := mem_cod.mp hy
    have := ht _ hx
    have h2 := hu _ hx
    simp only at this h2
    rw [hs₂, mul_sub, ← mul_assoc, h2, this, hGq _ hx, sub_self]
  -- the core: equivalent idempotents of `cRc` and `dRd` on which `s₁`, `s₂` act injectively
  have core : ∀ U V : R, IsIdempotentElem U → IsIdempotentElem V → U * c = U → V * d = V →
      IsoIdemElem U V → (∀ y, y * U = y → y * s₁ = 0 → y = 0) →
      (∀ y, y * V = y → y * s₂ = 0 → y = 0) → U = 0 := by
    intro U V hU hV hUc hVd hUV hLU hLV
    obtain ⟨a, b, hUa, haV, hVb, hbU, hab, hba⟩ := IsoIdemElem.exists_corner hU hV hUV
    refine eq_zero_of_mutual hmax (z₁ := U) (z₂ := a) (w₁ := a) (w₂ := b) hUa hab
      ((Ideal.span_singleton_le_iff_mem _).2 ((memp U).2 hUc))
      ((Ideal.span_singleton_le_iff_mem _).2 ((memq a).2 (by rw [← haV, mul_assoc, hVd])))
      (Submodule.disjoint_def.2 fun x hx hxG => ?_)
      (Submodule.disjoint_def.2 fun y hy hyG => ?_)
    · obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
      exact hLU _ (by rw [mul_assoc, hU.eq]) (hdomG _ hxG)
    · obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy
      exact hLV _ (by rw [mul_assoc, haV]) (hcodG _ hyG)
  -- the kernels in `R̄`
  have hcs : π c * π s₁ = π s₁ := by
    rw [← map_mul, hs₁, mul_sub, ← mul_assoc, hct, hc.eq]
  have hds : π d * π s₂ = π s₂ := by
    rw [← map_mul, hs₂, mul_sub, ← mul_assoc, hdu, hd.eq]
  have hπc' : IsIdempotentElem (π c) := by rw [hπc]; exact hc₁
  have hπd' : IsIdempotentElem (π d) := by rw [hπd]; exact hd₁
  obtain ⟨k, hk, hck, hkc, hks, hkmax⟩ := exists_idem_ker hreg hπc' hcs
  obtain ⟨k', hk', hdk', hk'd, hk's, hk'max⟩ := exists_idem_ker hreg hπd' hds
  have hkt : k * π t * π u = k := by
    rw [hs₁, map_sub, mul_sub, sub_eq_zero, map_mul, hkc] at hks
    rw [mul_assoc, hks]
  have hk'u : k' * π u * π t = k' := by
    rw [hs₂, map_sub, mul_sub, sub_eq_zero, map_mul, hk'd] at hk's
    rw [mul_assoc, hk's]
  have e1 : k * π t * k' = k * π t := hk'max _ (by rw [mul_assoc, ← map_mul, htd])
    (by rw [hs₂, map_sub, map_mul, mul_sub, ← mul_assoc, hkt, mul_assoc, ← map_mul, htd,
      sub_self])
  have e2 : k' * π u * k = k' * π u := hkmax _ (by rw [mul_assoc, ← map_mul, huc])
    (by rw [hs₁, map_sub, map_mul, mul_sub, ← mul_assoc, hk'u, mul_assoc, ← map_mul, huc,
      sub_self])
  have hkk' : IsoIdemElem k k' :=
    ⟨k * π t, k' * π u, by rw [← mul_assoc, e1, hkt], by rw [← mul_assoc, e2, hk'u]⟩
  -- the leftovers
  set p₀ := π c - k with hp₀def
  set q₀ := π d - k' with hq₀def
  have hp₀ : IsIdempotentElem p₀ := IsIdempotentElem.sub hk hπc' hkc hck
  have hq₀ : IsIdempotentElem q₀ := IsIdempotentElem.sub hk' hπd' hk'd hdk'
  have hp₀c : p₀ * π c = p₀ := by rw [hp₀def, sub_mul, hπc'.eq, hkc]
  have hcp₀ : π c * p₀ = p₀ := by rw [hp₀def, mul_sub, hπc'.eq, hck]
  have hq₀d : q₀ * π d = q₀ := by rw [hq₀def, sub_mul, hπd'.eq, hk'd]
  have hdq₀ : π d * q₀ = q₀ := by rw [hq₀def, mul_sub, hπd'.eq, hdk']
  have kill : ∀ r, p₀ * r * q₀ = 0 := by
    intro r
    obtain ⟨y, hxyx, -, -, h1, h2, h3, h4⟩ := regular_pair hreg hp₀ hq₀ (x := p₀ * r * q₀)
      (by rw [← mul_assoc, ← mul_assoc, hp₀.eq]) (by rw [mul_assoc, hq₀.eq])
    obtain ⟨U, V, hU, hV, -, hUc, -, hVd, hπU, hπV, hUV⟩ := lift_pair hlift hc hd hxyx
      (by rw [← h2, ← mul_assoc, hcp₀]) (by rw [← h1, mul_assoc, hp₀c])
      (by rw [← h4, ← mul_assoc, hdq₀]) (by rw [← h3, mul_assoc, hq₀d])
    have hU0 := core U V hU hV hUc hVd hUV
      (eq_zero_of_mul_eq_zero_of_lift hreg hU (by rw [hπU]; exact lemmaL_hyp hπc' hkc hkmax h1))
      (eq_zero_of_mul_eq_zero_of_lift hreg hV (by rw [hπV]; exact lemmaL_hyp hπd' hk'd hk'max h3))
    rw [← hxyx, ← hπU, hU0, map_zero, zero_mul]
  have kill' : ∀ r, q₀ * r * p₀ = 0 := by
    intro r
    obtain ⟨y, hxyx, -, -, h1, h2, h3, h4⟩ := regular_pair hreg hq₀ hp₀ (x := q₀ * r * p₀)
      (by rw [← mul_assoc, ← mul_assoc, hq₀.eq]) (by rw [mul_assoc, hp₀.eq])
    obtain ⟨U, V, hU, hV, -, hUd, -, hVc, hπU, hπV, hUV⟩ := lift_pair hlift hd hc hxyx
      (by rw [← h2, ← mul_assoc, hdq₀]) (by rw [← h1, mul_assoc, hq₀d])
      (by rw [← h4, ← mul_assoc, hcp₀]) (by rw [← h3, mul_assoc, hp₀c])
    have hV0 := core V U hV hU hVc hUd hUV.symm
      (eq_zero_of_mul_eq_zero_of_lift hreg hV (by rw [hπV]; exact lemmaL_hyp hπc' hkc hkmax h3))
      (eq_zero_of_mul_eq_zero_of_lift hreg hU (by rw [hπU]; exact lemmaL_hyp hπd' hk'd hk'max h1))
    rw [← hxyx, mul_assoc, ← hπV, hV0, map_zero, mul_zero]
  -- `1 - p₀ = (1 - c̄) + k ~ (1 - d̄) + k' = 1 - q₀`
  have hce : π c * e = 0 := by
    rw [hπc, show e = 1 - p by rw [hpdef, sub_sub_cancel], mul_sub, mul_one, hc₁p, sub_self]
  have hdf : π d * f = 0 := by
    rw [hπd, show f = 1 - q by rw [hqdef, sub_sub_cancel], mul_sub, mul_one, hd₁q, sub_self]
  have hcc : IsoIdemElem (1 - π c) e := by
    refine ⟨1 - p, 1 - π c, ?_, ?_⟩
    · rw [sub_mul, one_mul, mul_sub, mul_one, hπc, hpc₁]; abel
    · rw [hpdef, sub_sub_cancel, sub_mul, one_mul, hce, sub_zero]
  have hdd : IsoIdemElem f (1 - π d) := by
    refine ⟨1 - π d, 1 - q, ?_, ?_⟩
    · rw [hqdef, sub_sub_cancel, sub_mul, one_mul, hdf, sub_zero]
    · rw [sub_mul, one_mul, mul_sub, mul_one, hπd, hqd₁]; abel
  have hcd_iso : IsoIdemElem (1 - π c) (1 - π d) :=
    IsoIdemElem.trans hπc'.one_sub hπd'.one_sub hcc
      (IsoIdemElem.trans he hπd'.one_sub hef hdd)
  have hiso0 : IsoIdemElem (1 - p₀) (1 - q₀) := by
    have e1 : 1 - p₀ = (1 - π c) + k := by rw [hp₀def]; abel
    have e2 : 1 - q₀ = (1 - π d) + k' := by rw [hq₀def]; abel
    rw [e1, e2]
    refine IsoIdemElem.add hπc'.one_sub hk hπd'.one_sub hk' ?_ ?_ ?_ ?_ hcd_iso hkk'
    · rw [sub_mul, one_mul, hck, sub_self]
    · rw [mul_sub, mul_one, hkc, sub_self]
    · rw [sub_mul, one_mul, hdk', sub_self]
    · rw [mul_sub, mul_one, hk'd, sub_self]
  have hp00 : p₀ = 0 := eq_zero_of_strongly_orthogonal_quot hlift hL hR hp₀ hq₀ kill kill' hiso0
  have hq00 : q₀ = 0 :=
    eq_zero_of_strongly_orthogonal_quot hlift hL hR hq₀ hp₀ kill' kill hiso0.symm
  have hck' : π c = k := sub_eq_zero.mp hp00
  have hdk'' : π d = k' := sub_eq_zero.mp hq00
  have hpc : IsoIdemElem p (π c) := ⟨p, π c, by rw [hπc, hpc₁], by rw [hπc, hc₁p]⟩
  have hdq : IsoIdemElem (π d) q := ⟨π d, q, by rw [hπd, hd₁q], by rw [hπd, hqd₁]⟩
  rw [← hck', ← hdk''] at hkk'
  exact IsoIdemElem.trans hp hq hpc (IsoIdemElem.trans hπc' hq hkk' hdq)

end Comparability

/-! ## Internal cancellation and unit regularity of `R ⧸ J` -/

section Cancellation

open FIRegularUnitRegular

/-- **Internal cancellation in `R ⧸ J`**: `FIRegularUnitRegular.isoIdemElem_one_sub`, with the disjoint case
supplied by `isoIdemElem_one_sub_of_disjoint`. -/
theorem isoIdemElem_one_sub (hlift : P50.LiftRad R)
    (hreg : IsVonNeumannRegular (R ⧸ Ring.jacobson R)) (hL : P_108.left R) (hR : P_108.right R)
    {e f : R ⧸ Ring.jacobson R} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hef : IsoIdemElem e f) : IsoIdemElem (1 - e) (1 - f) := by
  set p := 1 - e with hpdef
  set q := 1 - f with hqdef
  have hp : IsIdempotentElem p := he.one_sub
  have hq : IsIdempotentElem q := hf.one_sub
  obtain ⟨g, hg, hpg, hgp, hgw, hgmax⟩ := exists_idem_ker hreg hp (w := p * (1 - q))
    (by rw [← mul_assoc, hp.eq])
  have hgq : g * q = g := by
    rw [← mul_assoc, hgp, mul_sub, mul_one, sub_eq_zero] at hgw
    exact hgw.symm
  set g₂ := q * g with hg₂def
  have hg₂ : IsIdempotentElem g₂ := by
    change q * g * (q * g) = q * g
    rw [show q * g * (q * g) = q * (g * q) * g by noncomm_ring, hgq, mul_assoc, hg.eq]
  have hqg₂ : q * g₂ = g₂ := by rw [hg₂def, ← mul_assoc, hq.eq]
  have hg₂q : g₂ * q = g₂ := by rw [hg₂def, mul_assoc, hgq]
  have hgg₂ : IsoIdemElem g g₂ := ⟨g, q * g, by rw [← mul_assoc, hgq, hg.eq], by
    rw [mul_assoc, hg.eq]⟩
  have hep : e * p = 0 := by rw [hpdef, mul_sub, mul_one, he.eq, sub_self]
  have hpe : p * e = 0 := by rw [hpdef, sub_mul, one_mul, he.eq, sub_self]
  have hfq : f * q = 0 := by rw [hqdef, mul_sub, mul_one, hf.eq, sub_self]
  have hqf : q * f = 0 := by rw [hqdef, sub_mul, one_mul, hf.eq, sub_self]
  have heg : e * g = 0 := by rw [← hpg, ← mul_assoc, hep, zero_mul]
  have hge : g * e = 0 := by rw [← hgp, mul_assoc, hpe, mul_zero]
  have hfg₂ : f * g₂ = 0 := by rw [← hqg₂, ← mul_assoc, hfq, zero_mul]
  have hg₂f : g₂ * f = 0 := by rw [← hg₂q, mul_assoc, hqf, mul_zero]
  have he' : IsIdempotentElem (e + g) := by
    change (e + g) * (e + g) = e + g
    rw [add_mul, mul_add, mul_add, he.eq, hg.eq, heg, hge]; abel
  have hf' : IsIdempotentElem (f + g₂) := by
    change (f + g₂) * (f + g₂) = f + g₂
    rw [add_mul, mul_add, mul_add, hf.eq, hg₂.eq, hfg₂, hg₂f]; abel
  have hiso' : IsoIdemElem (e + g) (f + g₂) :=
    IsoIdemElem.add he hg hf hg₂ heg hge hfg₂ hg₂f hef hgg₂
  have e1 : 1 - (e + g) = p - g := by rw [hpdef]; abel
  have e2 : 1 - (f + g₂) = q - g₂ := by rw [hqdef]; abel
  have hrest : IsoIdemElem (p - g) (q - g₂) := by
    rw [← e1, ← e2]
    refine isoIdemElem_one_sub_of_disjoint hlift hreg hL hR he' hf' hiso' fun x hx1 hx2 => ?_
    rw [e1] at hx1
    rw [e2] at hx2
    have hxp : x * p = x := by
      rw [← hx1, mul_assoc, sub_mul, hp.eq, hgp]
    have hxq : x * q = x := by
      rw [← hx2, mul_assoc, sub_mul, hq.eq, hg₂q]
    have hxg : x * g = 0 := by
      rw [← hx1, mul_assoc, sub_mul, hpg, hg.eq, sub_self, mul_zero]
    have hxg' : x * g = x := hgmax x hxp (by rw [← mul_assoc, hxp, mul_sub, mul_one, hxq,
      sub_self])
    rw [← hxg', hxg]
  have hpg' : IsIdempotentElem (p - g) := IsIdempotentElem.sub hg hp hgp hpg
  have hqg' : IsIdempotentElem (q - g₂) := IsIdempotentElem.sub hg₂ hq hg₂q hqg₂
  have := IsoIdemElem.add hg hpg' hg₂ hqg'
    (by rw [mul_sub, hgp, hg.eq, sub_self]) (by rw [sub_mul, hpg, hg.eq, sub_self])
    (by rw [mul_sub, hg₂q, hg₂.eq, sub_self]) (by rw [sub_mul, hqg₂, hg₂.eq, sub_self])
    hgg₂ hrest
  simpa using this

/-- If idempotents lift modulo `J`, `R ⧸ J` is regular, and
`R` is FI-injective on both sides, then `R ⧸ J` is unit-regular. -/
theorem isUnitRegular_quot (hlift : P50.LiftRad R)
    (hreg : IsVonNeumannRegular (R ⧸ Ring.jacobson R)) (hL : P_108.left R) (hR : P_108.right R) :
    IsUnitRegular (R ⧸ Ring.jacobson R) := by
  intro x
  obtain ⟨y, hy⟩ := hreg x
  set x' := y * x * y with hx'
  have h1 : x * x' * x = x := by
    rw [hx']
    calc x * (y * x * y) * x = (x * y * x) * y * x := by noncomm_ring
      _ = x := by rw [← hy, ← hy]
  have h2 : x' * x * x' = x' := by
    rw [hx']
    calc y * x * y * x * (y * x * y) = y * (x * y * x) * y * x * y := by noncomm_ring
      _ = y * x * y := by
        rw [← hy, show y * x * y * x * y = y * (x * y * x) * y by noncomm_ring, ← hy]
  have hp : IsIdempotentElem (x * x') := by
    change x * x' * (x * x') = x * x'
    rw [← mul_assoc, h1]
  have hq : IsIdempotentElem (x' * x) := by
    change x' * x * (x' * x) = x' * x
    rw [← mul_assoc, h2]
  obtain ⟨u, hu⟩ := exists_unit_of_isoIdemElem_one_sub h1 h2
    (isoIdemElem_one_sub hlift hreg hL hR hp hq ⟨x, x', rfl, rfl⟩)
  exact ⟨u, hu.symm⟩

/-- **T_100618**: a semiregular ring that is FI-injective on both sides has stable range 1 and is
clean. -/
theorem p27_and_p52 (h50 : P_50 R) (hL : P_108.left R) (hR : P_108.right R) :
    P_27 R ∧ P_52 R := by
  have hur := isUnitRegular_quot h50.1 h50.2 hL hR
  refine ⟨isStableRange1_of_quotient_jacobson (isStableRange1_of_isUnitRegular hur), ?_⟩
  refine isClean_of_quotient_jacobson (fun b hb => ?_) (T_48 hur)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨e, he, hex⟩ := h50.1 x hb
  exact ⟨e, he, hex⟩

end Cancellation

end FISemiregular

end DartLean
