module

public import DartLean.Slop.CSContinuous.QuasiContinuousSemiperfect
public import DartLean.Slop.RingProperties.P_7.Def
public import DartLean.Slop.RingProperties.P_39.Def

@[expose] public section

universe u

namespace DartLean

/-! # Baer ∧ orthogonally finite ∧ left co-Hopfian ⟹ semiprimary (T_100828 engine)

* `BaerCoHopfian.inf_leftAnnihilator_eq_bot`: in a Baer ring, for a primitive idempotent `e` and
  `0 ≠ d ∈ eRe`, `R e ∩ l(d) = 0`.  Only `l(d) = R g` (`g² = g`) is used.
* `BaerCoHopfian.exists_corner_leftInv`: adding left co-Hopfian, every nonzero `d ∈ eRe` is left
  invertible in `eRe`; hence `e` is local and `e J e = 0`.
* `BaerCoHopfian.jacobson_pow_eq_bot`: if `1 = ∑ᵢ eᵢ` (`n` summands, no orthogonality or
  idempotence needed) and every `eᵢ J eᵢ = 0`, then `Jⁿ = 0` (pigeonhole on the `eᵢ` inserted
  between factors).
-/

namespace BaerCoHopfian

variable {R : Type u} [Ring R]

/-- **The Baer step.**  For a primitive idempotent `e` and `0 ≠ d ∈ eRe`, write `l(d) = R g`.
Then `h = e (1 - g) e` is an idempotent of `eRe` with `h d = d`, so `h = e`, and every
`z ∈ R e ∩ l(d)` is `z = z h = (z - z g) e = 0`. -/
theorem inf_leftAnnihilator_eq_bot (h7 : P_7 R) {e d : R} (he : TauCeti.IsPrimitiveIdempotent e)
    (hed : e * d = d) (hd : d ≠ 0) :
    (Ideal.span {e} : Ideal R) ⊓ leftAnnihilator {d} = ⊥ := by
  have hei := he.isIdempotentElem
  obtain ⟨g, hg, hL⟩ := (P7.isCompl_iff_eq_span _).mp (h7 {d})
  have hmem : ∀ r : R, r * d = 0 ↔ r * g = r := by
    intro r
    rw [← mem_leftAnnihilator_singleton, hL, TauCeti.mem_span_singleton_iff_mul_eq_self hg]
  have hgd : g * d = 0 := (hmem g).mpr hg.eq
  set h₀ : R := e * (1 - g) * e with hh₀
  have h₀d : h₀ * d = d := by
    calc e * (1 - g) * e * d = e * ((1 - g) * (e * d)) := by simp only [mul_assoc]
      _ = d := by rw [hed, sub_mul, one_mul, hgd, sub_zero, hed]
  have h₀e : h₀ * e = h₀ := by rw [hh₀, mul_assoc, hei.eq]
  have eh₀ : e * h₀ = h₀ := by rw [hh₀, ← mul_assoc, ← mul_assoc, hei.eq]
  have hs : h₀ * g - e * g = h₀ - e := by
    rw [← sub_mul]
    exact (hmem _).mp (by rw [sub_mul, h₀d, hed, sub_self])
  have key : h₀ * (1 - g) = e * (1 - g) := by
    rw [mul_sub, mul_sub, mul_one, mul_one]
    calc h₀ - h₀ * g = h₀ - (h₀ * g - e * g) - e * g := by abel
      _ = h₀ - (h₀ - e) - e * g := by rw [hs]
      _ = e - e * g := by abel
  have hidem : IsIdempotentElem h₀ := by
    change h₀ * h₀ = h₀
    calc h₀ * h₀ = h₀ * e * (1 - g) * e := by rw [hh₀]; simp only [mul_assoc]
      _ = h₀ := by rw [h₀e, key]
  rcases he.eq_zero_or_eq hidem eh₀ h₀e with h0 | h0
  · exact absurd (by rw [← h₀d, h0, zero_mul]) hd
  rw [Submodule.eq_bot_iff]
  rintro z ⟨hz1, hz2⟩
  have hze : z * e = z := (TauCeti.mem_span_singleton_iff_mul_eq_self hei).mp hz1
  have hzg : z * g = z := (hmem z).mp (mem_leftAnnihilator_singleton.mp hz2)
  calc z = z * h₀ := by rw [h0, hze]
    _ = (z * e) * (1 - g) * e := by rw [hh₀]; simp only [mul_assoc]
    _ = 0 := by rw [hze, mul_sub, mul_one, hzg, sub_self, zero_mul]

/-- With left co-Hopfian added, every nonzero `d ∈ eRe` is left invertible in `eRe`. -/
theorem exists_corner_leftInv (h7 : P_7 R) (h83 : P_83.left R) {e d : R}
    (he : TauCeti.IsPrimitiveIdempotent e) (hed : e * d = d) (hde : d * e = d) (hd : d ≠ 0) :
    ∃ b : R, e * b = b ∧ b * e = b ∧ b * d = e :=
  QuasiContinuousSemiperfect.exists_corner_leftInv_of_p83 h83 he.isIdempotentElem hed hde
    (inf_leftAnnihilator_eq_bot h7 he hed hd)

theorem isLocalIdempotent (h7 : P_7 R) (h83 : P_83.left R) {e : R}
    (he : TauCeti.IsPrimitiveIdempotent e) : IsLocalIdempotent e := by
  have hei := he.isIdempotentElem
  refine isLocalIdempotent_of_leftInv_dichotomy hei he.ne_zero fun a hea hae => ?_
  by_cases ha : a = 0
  · exact Or.inr ⟨e, hei.eq, hei.eq, by rw [ha, sub_zero, hei.eq]⟩
  · exact Or.inl (exists_corner_leftInv h7 h83 he hea hae ha)

/-- `e J e = 0` for a primitive idempotent `e`: a nonzero `e x e` would have a left inverse in
`eRe`, putting the nonzero idempotent `e` into `J`. -/
theorem mul_mul_eq_zero (h7 : P_7 R) (h83 : P_83.left R) {e : R}
    (he : TauCeti.IsPrimitiveIdempotent e) {x : R} (hx : x ∈ Ring.jacobson R) :
    e * x * e = 0 := by
  have hei := he.isIdempotentElem
  by_contra hd
  obtain ⟨b, -, -, hb⟩ := exists_corner_leftInv h7 h83 he
    (by rw [← mul_assoc, ← mul_assoc, hei.eq]) (by rw [mul_assoc, hei.eq]) hd
  have heJ : e ∈ Ring.jacobson R := by
    rw [← hb]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hx))
  have hu : IsUnit (1 - e) := by
    have h := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp heJ (-1)
    simpa [sub_eq_add_neg] using h
  apply he.ne_zero
  have : e * (1 - e) = 0 := by rw [mul_sub, mul_one, hei.eq, sub_self]
  exact hu.mul_left_eq_zero.mp this

section Nilpotent

variable {κ : Type*} {e : κ → R}

/-- Telescoping: if `z J eᵢ = 0`, then inserting `eᵢ + g` or `g` between factors from `J` gives
the same product after `z`. -/
theorem mul_prod_add_eq (i : κ) (g : R) :
    ∀ (L : List R), (∀ x ∈ L, x ∈ Ring.jacobson R) → ∀ z : R,
      (∀ j ∈ Ring.jacobson R, z * j * e i = 0) →
      z * (L.map (· * (e i + g))).prod = z * (L.map (· * g)).prod := by
  intro L
  induction L with
  | nil => intros; simp
  | cons x L ih =>
    intro hL z hz
    have hx : x ∈ Ring.jacobson R := hL x List.mem_cons_self
    have hL' : ∀ y ∈ L, y ∈ Ring.jacobson R := fun y hy => hL y (List.mem_cons_of_mem _ hy)
    have hz' : ∀ j ∈ Ring.jacobson R, z * x * g * j * e i = 0 := by
      intro j hj
      have : x * g * j ∈ Ring.jacobson R := by rw [mul_assoc]; exact Ideal.mul_mem_right _ _ hx
      rw [show z * x * g * j = z * (x * g * j) by simp only [mul_assoc]]
      exact hz _ this
    have h1 : z * (x * e i) = 0 := by rw [← mul_assoc]; exact hz x hx
    simp only [List.map_cons, List.prod_cons]
    set P := (L.map (· * (e i + g))).prod
    calc z * (x * (e i + g) * P) = z * (x * e i) * P + z * x * g * P := by
          simp only [mul_add, add_mul, mul_assoc]
      _ = z * x * g * (L.map (· * g)).prod := by rw [h1, zero_mul, zero_add, ih hL' _ hz']
      _ = z * (x * g * (L.map (· * g)).prod) := by simp only [mul_assoc]

variable (hJ : ∀ i, ∀ x ∈ Ring.jacobson R, e i * x * e i = 0)
include hJ

/-- The pigeonhole claim: with `f_T = ∑_{i ∈ T} eᵢ`, a product `eᵢ (x₁ f_T) ⋯ (x_m f_T)` with
`i ∈ T`, `xₖ ∈ J` and `m ≥ |T|` vanishes. -/
theorem mul_prod_eq_zero :
    ∀ (n : ℕ) (T : Finset κ), T.card = n → ∀ i ∈ T, ∀ L : List R,
      (∀ x ∈ L, x ∈ Ring.jacobson R) → n ≤ L.length →
      e i * (L.map (· * ∑ j ∈ T, e j)).prod = 0 := by
  classical
  intro n
  induction n with
  | zero =>
    intro T hT i hi
    simp [Finset.card_eq_zero.mp hT] at hi
  | succ n ih =>
    intro T hT i hi L hL hlen
    rw [← Finset.add_sum_erase T e hi,
      mul_prod_add_eq i _ L hL (e i) fun j hj => hJ i j hj]
    obtain ⟨x, L', rfl⟩ : ∃ x L', L = x :: L' := by
      cases L with
      | nil => simp at hlen
      | cons x L' => exact ⟨x, L', rfl⟩
    have hL' : ∀ y ∈ L', y ∈ Ring.jacobson R := fun y hy => hL y (List.mem_cons_of_mem _ hy)
    have hcard : (T.erase i).card = n := by rw [Finset.card_erase_of_mem hi, hT]; rfl
    simp only [List.map_cons, List.prod_cons]
    rw [Finset.mul_sum (T.erase i) e x, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [show e i * (x * e j * (L'.map (· * ∑ j ∈ T.erase i, e j)).prod) =
      e i * x * (e j * (L'.map (· * ∑ j ∈ T.erase i, e j)).prod) by simp only [mul_assoc],
      ih (T.erase i) hcard j hj L' hL' (by simpa using hlen), mul_zero]

/-- **`J^{|κ|} = 0`** when `1 = ∑ eᵢ` and every `eᵢ J eᵢ = 0`. -/
theorem jacobson_pow_eq_bot [Fintype κ] (hsum : ∑ i, e i = 1) : Ring.jacobson R ^ Fintype.card κ = ⊥ := by
  classical
  have hprod : ∀ L : List R, (∀ x ∈ L, x ∈ Ring.jacobson R) → Fintype.card κ ≤ L.length →
      L.prod = 0 := by
    intro L hL hlen
    have h := fun i => mul_prod_eq_zero hJ _ Finset.univ rfl i (Finset.mem_univ i) L hL hlen
    simp only [hsum, mul_one, List.map_id'] at h
    rw [← one_mul L.prod, ← hsum, Finset.sum_mul]
    exact Finset.sum_eq_zero fun i _ => h i
  have key : ∀ n : ℕ, ∀ y ∈ Ring.jacobson R ^ n, ∀ L : List R,
      (∀ x ∈ L, x ∈ Ring.jacobson R) → Fintype.card κ ≤ L.length + n → L.prod * y = 0 := by
    intro n
    induction n with
    | zero =>
      intro y _ L hL hlen
      rw [hprod L hL (by simpa using hlen), zero_mul]
    | succ n ih =>
      intro y hy L hL hlen
      rw [Ideal.IsTwoSided.pow_succ] at hy
      refine Submodule.smul_induction_on (p := fun y => L.prod * y = 0) hy ?_ ?_
      · intro a ha b hb
        have := ih b hb (L ++ [a]) (by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact hL x hx
          · rw [List.mem_singleton.mp hx]; exact ha) (by simp; omega)
        rw [List.prod_append, List.prod_singleton, mul_assoc] at this
        simpa [smul_eq_mul] using this
      · intro y₁ y₂ h₁ h₂
        rw [mul_add, h₁, h₂, add_zero]
  rw [Submodule.eq_bot_iff]
  intro y hy
  simpa using key _ y hy [] (by simp) (by simp)

end Nilpotent

/-- **T_100828 core**: Baer ∧ orthogonally finite ∧ left co-Hopfian ⟹ semiprimary. -/
theorem isSemiprimaryRing (h7 : P_7 R) (h39 : P_39 R) (h83 : P_83.left R) :
    IsSemiprimaryRing R := by
  obtain ⟨l, hprim, -, -, hsum⟩ := exists_splitsIntoPrimitives_one h39
  have hsp := isSemiperfectRing_of_sum_local
    (fun x hx => Or.inr (isLocalIdempotent h7 h83 (hprim x hx))) hsum
  refine ⟨hsp.1, ⟨l.length, ?_⟩⟩
  let e : Fin l.length → R := fun i => l.get i
  have hsum' : ∑ i, e i = 1 := by
    rw [← hsum, ← List.sum_ofFn]
    simp [e, List.ofFn_getElem]
  have h := jacobson_pow_eq_bot (e := e)
    (fun i x hx => mul_mul_eq_zero h7 h83 (hprim _ (List.get_mem l i)) hx) hsum'
  simpa using h

end BaerCoHopfian

end DartLean
