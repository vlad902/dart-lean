module

public import DartLean.RingProperties.P_2.Def
public import DartLean.Slop.RingProperties.P_38.Def
public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.Slop.RingProperties.P_107.Def
public import DartLean.Slop.RingProperties.P_156.Def
public import DartLean.Slop.Injectivity.SimpleInjective


@[expose] public section

namespace DartLean

universe u

/-! # Left McCoy rings: minimal idempotents are central (T_100918, T_100919, T_100920)

* `McCoyMinIdem.mul_comm_of_isAtom`: in a left McCoy ring, an idempotent `e`
  with `R e` a minimal left ideal is central.  The left Peirce pair `f = e + u t`,
  `g = (1 - e) - u t` (`u = e r (1 - e)`) gives `e R (1 - e) = 0`; minimality of `R e` then kills
  `(1 - e) R e`.  No semiprimeness is needed.
* `McCoyMinIdem.exists_idem_of_isLeftNonsingular`: in a left nonsingular ring
  every minimal left ideal `L` contains `y ≠ 0` with `e y = y` for an idempotent `e` with `R e`
  minimal.
* `McCoyMinIdem.isDivisionRing_of_isAtom_top`: if `R` itself is a minimal left ideal, `R` is a
  division ring.
* `McCoyMinIdem.P_107_left`: left nonsingular ∧ left McCoy ⟹ left simple-injective.
* `McCoyMinIdem.isDivisionRing_of_isAtom`: left McCoy ∧ directly irreducible ∧ an idempotent
  generating a minimal left ideal ⟹ division ring.
-/

namespace McCoyMinIdem

open Polynomial

variable {R : Type u} [Ring R]

/-- A nonzero left ideal below a minimal left ideal equals it. -/
theorem eq_of_le_of_ne_bot {A B : Ideal R} (hB : IsAtom B) (hle : A ≤ B) (h0 : A ≠ ⊥) :
    A = B :=
  (hB.le_iff.mp hle).resolve_left h0

/-- **Step 1** of `McCoyMinIdem.mul_comm_of_isAtom`.  In a left McCoy ring, if `R e` is a minimal
left ideal for the idempotent `e`, then `e r (1 - e) = 0`. -/
theorem mul_mul_one_sub_eq_zero (hmc : P_156.left R) {e : R} (he : IsIdempotentElem e)
    (hat : IsAtom (Ideal.span ({e} : Set R))) (r : R) : e * r * (1 - e) = 0 := by
  by_contra hu0
  set u := e * r * (1 - e) with hu
  have hEE : e * e = e := he.eq
  have h1 : e * u = u := by rw [hu, ← mul_assoc, ← mul_assoc, hEE]
  have h2 : u * e = 0 := by rw [hu, mul_assoc, sub_mul, one_mul, hEE, sub_self, mul_zero]
  have huu : u * u = 0 := by
    calc u * u = u * (e * u) := by rw [h1]
      _ = 0 := by rw [← mul_assoc, h2, zero_mul]
  have hE1 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, hEE, sub_self]
  have hu1 : u * (1 - e) = u := by rw [mul_sub, mul_one, h2, sub_zero]
  set f : R[X] := C e + C u * X with hf
  set g : R[X] := C (1 - e) - C u * X with hg
  have hf0 : f ≠ 0 := fun h => hu0 (by simpa [f, coeff_one] using congrArg (fun p => p.coeff 1) h)
  have hg0 : g ≠ 0 := fun h => hu0 (by simpa [g, coeff_one] using congrArg (fun p => p.coeff 1) h)
  have hfg : f * g = 0 := by
    have hX : ∀ a : R, X * C a = C a * X := fun a => X_mul_C a
    have hXu : X * (C u * X) = C u * (X * X) := by rw [← mul_assoc, hX, mul_assoc]
    calc f * g = C (e * (1 - e)) + C (u * (1 - e) - e * u) * X - C (u * u) * X * X := by
          simp only [f, g, add_mul, mul_sub, C_mul, C_sub, sub_mul, mul_assoc, hX, hXu]
          abel
      _ = 0 := by rw [hE1, hu1, h1, huu, sub_self]; simp
  obtain ⟨ρ, hρ, hρg⟩ := hmc f g hf0 hg0 hfg
  have c0 : ρ * (1 - e) = 0 := by simpa [g, coeff_one] using congrArg (fun p => p.coeff 0) hρg
  have c1 : ρ * u = 0 := by simpa [g, coeff_one] using congrArg (fun p => p.coeff 1) hρg
  have hρe : ρ = ρ * e := by rw [mul_sub, mul_one, sub_eq_zero] at c0; exact c0
  have hle : Ideal.span ({ρ} : Set R) ≤ Ideal.span {e} := by
    rw [Ideal.span_singleton_le_iff_mem, hρe]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self e)
  have heq := eq_of_le_of_ne_bot hat hle (fun h => hρ (Ideal.span_singleton_eq_bot.mp h))
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp (heq ▸ Ideal.mem_span_singleton_self e)
  apply hu0
  rw [← h1, ← hs, mul_assoc, c1, mul_zero]

/-- In a left McCoy ring, an idempotent `e` with `R e` a minimal left ideal is
central. -/
theorem mul_comm_of_isAtom (hmc : P_156.left R) {e : R} (he : IsIdempotentElem e)
    (hat : IsAtom (Ideal.span ({e} : Set R))) (x : R) : e * x = x * e := by
  have h1 := mul_mul_one_sub_eq_zero hmc he hat
  have he0 : e ≠ 0 := fun h => hat.1 (by rw [h, Ideal.span_singleton_eq_bot])
  have h2 : ∀ r : R, (1 - e) * r * e = 0 := by
    intro r
    by_contra hy0
    have hle : Ideal.span ({(1 - e) * r * e} : Set R) ≤ Ideal.span {e} := by
      rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self e)
    have heq := eq_of_le_of_ne_bot hat hle (fun h => hy0 (Ideal.span_singleton_eq_bot.mp h))
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp (heq ▸ Ideal.mem_span_singleton_self e)
    apply he0
    calc e = e * e := he.eq.symm
      _ = e * (s * ((1 - e) * r * e)) := by rw [hs]
      _ = e * s * (1 - e) * (r * e) := by noncomm_ring
      _ = 0 := by rw [h1 s, zero_mul]
  have : e * x - x * e = e * x * (1 - e) - (1 - e) * x * e := by noncomm_ring
  rw [h1, h2, sub_zero] at this
  exact sub_eq_zero.mp this

/-- In a left nonsingular ring, a minimal left ideal `L` contains some `y ≠ 0`
with `e y = y` for an idempotent `e` such that `R e` is a minimal left ideal. -/
theorem exists_idem_of_isLeftNonsingular (hns : IsLeftNonsingular R) {L : Ideal R}
    (hL : IsAtom L) : ∃ e : R, IsIdempotentElem e ∧ IsAtom (Ideal.span ({e} : Set R)) ∧
      ∃ y ∈ L, y ≠ 0 ∧ e * y = y := by
  have hgen : ∀ z ∈ L, z ≠ 0 → ∀ w ∈ L, ∃ s : R, w = s * z := by
    intro z hz hz0 w hw
    have hle : Ideal.span ({z} : Set R) ≤ L := (Ideal.span_singleton_le_iff_mem _).mpr hz
    have heq := eq_of_le_of_ne_bot hL hle (fun h => hz0 (Ideal.span_singleton_eq_bot.mp h))
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp (heq ▸ hw)
    exact ⟨s, hs.symm⟩
  obtain ⟨y, hyL, hy0⟩ := (Submodule.ne_bot_iff L).mp hL.1
  have hness : ¬ IsEssential (leftAnnihilator ({y} : Set R)) := fun h => hy0 (hns y h)
  simp only [IsEssential, not_forall, not_not, exists_prop] at hness
  obtain ⟨K, hK0, hKl⟩ := hness
  obtain ⟨c, hcK, hc0⟩ := (Submodule.ne_bot_iff K).mp hK0
  have hcan : ∀ r : R, r * c * y = 0 → r * c = 0 := by
    intro r hr
    have hm : r * c ∈ leftAnnihilator ({y} : Set R) ⊓ K :=
      ⟨mem_leftAnnihilator_singleton.mpr hr, K.smul_mem r hcK⟩
    rw [hKl] at hm
    exact hm
  have hcy0 : c * y ≠ 0 := fun h => hc0 (by simpa using hcan 1 (by simpa using h))
  obtain ⟨s, hs⟩ := hgen (c * y) (L.smul_mem c hyL) hcy0 y hyL
  obtain ⟨e, he⟩ : ∃ e, e = s * c := ⟨_, rfl⟩
  have hey : e * y = y := by rw [he, mul_assoc, ← hs]
  have hidem : IsIdempotentElem e := by
    have h0 : (s * c * s - s) * c = 0 := by
      refine hcan _ ?_
      have : (s * c * s - s) * c * y = s * c * (s * c * y) - s * c * y := by noncomm_ring
      rw [this, ← he, hey, hey, sub_self]
    rw [sub_mul, sub_eq_zero] at h0
    calc e * e = s * c * s * c := by rw [he]; noncomm_ring
      _ = e := by rw [h0, he]
  have he0 : e ≠ 0 := fun h => hy0 (by rw [← hey, h, zero_mul])
  have hatom : IsAtom (Ideal.span ({e} : Set R)) := by
    refine ⟨fun h => he0 ((Ideal.span_singleton_eq_bot).mp h), fun B hB => ?_⟩
    by_contra hB0
    obtain ⟨k, hkB, hk0⟩ := (Submodule.ne_bot_iff B).mp hB0
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp (hB.le hkB)
    have hky : t * e * y ≠ 0 := by
      intro h
      apply hk0
      have h' : t * s * c * y = 0 := by rw [he] at h; simpa [mul_assoc] using h
      rw [he, ← mul_assoc, hcan _ h']
    obtain ⟨u, hu⟩ := hgen (t * e * y) (L.smul_mem (t * e) hyL) hky y hyL
    have heq : e = u * (t * e) := by
      have h0 : (s - u * t * s) * c = 0 := by
        refine hcan _ ?_
        have : (s - u * t * s) * c * y = s * c * y - u * (t * e * y) := by
          rw [he]; noncomm_ring
        rw [this, ← he, hey, ← hu, sub_self]
      rw [sub_mul, sub_eq_zero] at h0
      calc e = s * c := he
        _ = u * t * s * c := h0
        _ = u * (t * e) := by rw [he]; noncomm_ring
    apply hB.not_ge
    rw [Ideal.span_singleton_le_iff_mem, heq]
    exact B.smul_mem u hkB
  exact ⟨e, hidem, hatom, y, hyL, hy0, hey⟩

/-- If `R` is a minimal left ideal of itself, `R` is a division ring. -/
theorem isDivisionRing_of_isAtom_top (h : IsAtom (⊤ : Ideal R)) : IsDivisionRing R := by
  have hnt : Nontrivial R := by
    refine ⟨⟨1, 0, fun h10 => h.1 ?_⟩⟩
    rw [eq_bot_iff]
    intro x _
    rw [Submodule.mem_bot, ← mul_one x, h10, mul_zero]
  have hinv : ∀ a : R, a ≠ 0 → ∃ b : R, b * a = 1 := by
    intro a ha
    have heq := eq_of_le_of_ne_bot h le_top (fun h' => ha (Ideal.span_singleton_eq_bot.mp h'))
    exact Ideal.mem_span_singleton'.mp (heq ▸ Submodule.mem_top)
  refine ⟨hnt, fun a ha => ?_⟩
  obtain ⟨b, hba⟩ := hinv a ha
  have hb : b ≠ 0 := fun h0 => one_ne_zero (by rw [← hba, h0, zero_mul])
  obtain ⟨c, hcb⟩ := hinv b hb
  have hca : c = a := by
    calc c = c * (b * a) := by rw [hba, mul_one]
      _ = a := by rw [← mul_assoc, hcb, one_mul]
  exact ⟨⟨a, b, by rw [← hca, hcb], hba⟩, rfl⟩

/-- **Core of T_100919/T_100920.**  A left McCoy, directly irreducible ring with an idempotent `e` such
that `R e` is a minimal left ideal is a division ring: `e` is central
(`McCoyMinIdem.mul_comm_of_isAtom`), so `e = 1`. -/
theorem isDivisionRing_of_isAtom (hmc : P_156.left R) (h38 : P_38 R) {e : R}
    (he : IsIdempotentElem e) (hat : IsAtom (Ideal.span ({e} : Set R))) : IsDivisionRing R := by
  have hc := mul_comm_of_isAtom hmc he hat
  rcases (show P_38.toPred R from h38) e he hc with h0 | h1
  · exact absurd (by rw [h0, Ideal.span_singleton_eq_bot]) hat.1
  · rw [h1, Ideal.span_singleton_one] at hat
    exact isDivisionRing_of_isAtom_top hat

/-- **Core of T_100918.**  A left nonsingular left McCoy ring is left simple-injective.

Let `f : T → R` have simple image `L`.  `McCoyMinIdem.exists_idem_of_isLeftNonsingular` gives
`y ∈ L ∖ 0` and an idempotent `e` with `R e` minimal and `e y = y`; `e` is central
(`McCoyMinIdem.mul_comm_of_isAtom`), so `y = y e ∈ R e` and `L = R y = R e`. Hence
`f t = e f t = f (e t) = f (t e)`.  If `T e = 0` then `f = 0`; otherwise `R (t e) = R e` puts
`e ∈ T`, and `f t = f (t e) = t f e`. -/
theorem P_107_left (hns : P_73.left R) (hmc : P_156.left R) : P_107.left R := by
  rw [P_107_left_iff]
  intro T f hs
  set L := LinearMap.range f
  have hL : IsAtom L := isSimpleModule_iff_isAtom.mp hs
  obtain ⟨e, he, hat, y, hyL, hy0, hey⟩ := exists_idem_of_isLeftNonsingular hns hL
  have hcen := mul_comm_of_isAtom hmc he hat
  have hye : y * e = y := by rw [← hcen, hey]
  have hLe : L ≤ Ideal.span {e} := by
    have hle : Ideal.span ({y} : Set R) ≤ L := (Ideal.span_singleton_le_iff_mem _).mpr hyL
    have heq := eq_of_le_of_ne_bot hL hle (fun h => hy0 (Ideal.span_singleton_eq_bot.mp h))
    rw [← heq, Ideal.span_singleton_le_iff_mem, ← hye]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self e)
  have hwL : ∀ w ∈ L, e * w = w := by
    intro w hw
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp (hLe hw)
    rw [← mul_assoc, hcen t, mul_assoc, he.eq]
  have hfte : ∀ (t : R) (ht : t ∈ T) (hte : t * e ∈ T), f ⟨t, ht⟩ = f ⟨t * e, hte⟩ := by
    intro t ht hte
    have h1 : (⟨t * e, hte⟩ : T) = e • (⟨t, ht⟩ : T) := Subtype.ext (by simp [hcen t])
    rw [h1, map_smul, smul_eq_mul, hwL _ (LinearMap.mem_range_self f _)]
  have hTe : ∀ t ∈ T, t * e ∈ T := fun t ht => by rw [← hcen t]; exact T.smul_mem e ht
  by_cases hcase : ∃ t ∈ T, t * e ≠ 0
  · obtain ⟨t, ht, hte0⟩ := hcase
    have hle : Ideal.span ({t * e} : Set R) ≤ Ideal.span {e} := by
      rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self e)
    have heq := eq_of_le_of_ne_bot hat hle (fun h => hte0 (Ideal.span_singleton_eq_bot.mp h))
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp (heq ▸ Ideal.mem_span_singleton_self e)
    have heT : e ∈ T := by rw [← hu]; exact T.smul_mem u (hTe t ht)
    refine ⟨f ⟨e, heT⟩, fun x hx => ?_⟩
    rw [hfte x hx (hTe x hx)]
    have : (⟨x * e, hTe x hx⟩ : T) = x • (⟨e, heT⟩ : T) := Subtype.ext rfl
    rw [this, map_smul, smul_eq_mul]
  · push Not at hcase
    refine ⟨0, fun x hx => ?_⟩
    rw [hfte x hx (hTe x hx), mul_zero]
    have : (⟨x * e, hTe x hx⟩ : T) = 0 := Subtype.ext (hcase x hx)
    rw [this, map_zero]

end McCoyMinIdem

end DartLean
