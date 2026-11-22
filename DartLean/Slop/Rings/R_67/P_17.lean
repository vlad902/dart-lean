module

public import DartLean.Slop.Rings.R_67.Layers
public import DartLean.Slop.Rings.R_67.Symbol
public import DartLean.Slop.Socle.SocleDivisionQuotient

@[expose] public section

namespace DartLean

/-! # `RING_000067` is fully prime (`PROP_000017`)

The ideals of `R = κ(F) + M_fin(B)` are `0 ⊂ M_fin(I_B) ⊂ T ⊂ R` (Šter), and each
of the first three is prime.  With the Loewy layers of `Layers.lean` this is
`SocleDiv.p17_of_layers`: a proper ideal `I` containing layer `k` but not inside it would reach a
generator of layer `k`, hence contain layer `k + 1`; and each layer is prime because the entries
live in `B` (prime, since primitive), in `B / I_B = F((X))` (a field), and `R / T = F`. -/

universe u

namespace R_67.L

open SterS R_67

variable {prm : R_67.Param.{u}}

/-- Bergman's ring over any field is prime: it contains every rank-one map. -/
theorem R70sub_prime (F : Type u) [Field F] :
    ∀ a b : ↥(R_70sub F), (∀ r, a * r * b = 0) → a = 0 ∨ b = 0 := by
  intro a b hab
  by_contra hcon
  push Not at hcon
  obtain ⟨ha, hb⟩ := hcon
  have hcol : ∀ x : ↥(R_70sub F), x ≠ 0 → ∃ k, (x : E_70 F) (e_70 k) ≠ 0 := by
    intro x hx
    by_contra h
    push Not at h
    exact hx (Subtype.ext (Finsupp.basisSingleOne.ext fun k => by simpa [e_70] using h k))
  obtain ⟨k, hk⟩ := hcol b hb
  obtain ⟨m, hm⟩ := exists_coord_ne hk
  obtain ⟨l, hl⟩ := hcol a ha
  have h0 := congrArg (fun x : ↥(R_70sub F) => (x : E_70 F) (e_70 k))
    (hab ⟨EndFinsupp.rankOne m (e_70 l), toeplitz_70_rankOne m (e_70 l)⟩)
  change (a : E_70 F) (((b : E_70 F) (e_70 k)) m • e_70 l) = 0 at h0
  rw [map_smul] at h0
  rcases smul_eq_zero.mp h0 with h | h
  · exact hm h
  · exact hl h

theorem B_prime : ∀ a b : R_70F prm, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0 :=
  P_9.well_defined (sterEquiv (F_67 prm)) (R70sub_prime (F_67 prm))

theorem mk_mul_mk (a b : R_70F prm) (i j l : ℕ) : mk a i j * mk b j l = mk (a * b) i l :=
  Subtype.ext (by
    change muAt a i j * muAt b j l = muAt (a * b) i l
    rw [muAt_mul, ite_eq_left rfl])

theorem mk_eq_iff {c d : R_70F prm} {i j : ℕ} : mk c i j = mk d i j ↔ c = d := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have := congrArg (fun x : R_67 prm => entry x.val i j) h
  simpa only [val_mk, entry_muAt, ite_true] using this

/-- Entries are read off by sandwiching between matrix units. -/
theorem sandwich (z : R_67 prm) (p t : ℕ) :
    mk 1 0 p * z * mk 1 t 0 = mk (entry z.val p t) 0 0 := by
  rw [mk_mul_mul_mk, one_mul, mul_one]

theorem exists_entry_ne {x : R_67 prm} (hx : x ≠ 0) : ∃ p q, entry x.val p q ≠ 0 := by
  by_contra h
  push Not at h
  exact hx (Subtype.ext (ext_entry fun p q => by rw [h p q]; rfl))

theorem lay1_not {x : R_67 prm} (hx : ¬ Lay prm 1 x) :
    ∃ p q, symbol (F_67 prm) (F_67 prm) (entry x.val p q) ≠ 0 := by
  by_contra h
  push Not at h
  by_cases hfin : FinEntries x.val
  · exact hx ⟨hfin, h⟩
  · obtain ⟨lam, hlam, N, ⟨S, h1, h2⟩, hxe⟩ := exists_lam_of_not_fin hfin
    obtain ⟨p, hp⟩ : ∃ p, p ∉ S := ⟨S.sup id + 1, fun hmem => by
      have := Finset.le_sup (f := id) hmem
      simp only [id] at this
      omega⟩
    have hent : entry x.val p p = R_67.cF prm lam := by
      rw [hxe, R_67.kappa_eq, entry_add, entry_diag, ite_eq_left rfl,
        show entry N p p = 0 from h2 p p hp, add_zero]
    have := h p p
    rw [hent] at this
    have h1 : symbol (F_67 prm) (F_67 prm) (R_67.cF prm lam * R_67.cF prm lam⁻¹) = 0 := by
      rw [map_mul, this, zero_mul]
    rw [← map_mul, mul_inv_cancel₀ hlam, map_one, map_one] at h1
    exact one_ne_zero h1

theorem lay2_iff {x : R_67 prm} : Lay prm 2 x ↔ R_67.symb prm x = 0 := by
  refine ⟨fun h => R_67.lam_eq h (by rw [map_zero, zero_add]), fun h => ?_⟩
  obtain ⟨N, hN, hx⟩ := R_67.lam_spec x
  change FinEntries x.val
  rw [hx, show R_67.lam prm x = 0 from h, map_zero, zero_add]
  exact hN

theorem hreach : ∀ k < 3, ∀ x, ¬ Lay prm k x → ∀ g ∈ Gen prm k, ∃ r, ¬ Lay prm k (x * r * g) := by
  intro k hk x hx g hg
  match k, hk with
  | 0, _ =>
    obtain ⟨ρ, i, j, -, hρ0, rfl⟩ := hg
    obtain ⟨p, q, hpq⟩ := exists_entry_ne (hx : x ≠ 0)
    obtain ⟨c, hc⟩ : ∃ c, entry x.val p q * c * ρ ≠ 0 := by
      by_contra h
      push Not at h
      rcases B_prime _ _ h with h' | h'
      · exact hpq h'
      · exact hρ0 h'
    refine ⟨mk c q i, fun h0 => hc ?_⟩
    have h1 : mk 1 0 p * (x * mk c q i * mk ρ i j) = mk (entry x.val p q * c * ρ) 0 j := by
      rw [show x * mk c q i * mk ρ i j = x * mk (c * ρ) q j by
        rw [mul_assoc]; congr 1; exact Subtype.ext (by
          change muAt c q i * muAt ρ i j = muAt (c * ρ) q j
          rw [muAt_mul, ite_eq_left rfl]),
        ← mul_assoc, mk_mul_mul_mk, one_mul, mul_assoc]
    have h0' : x * mk c q i * mk ρ i j = 0 := h0
    rw [h0', mul_zero] at h1
    have := congrArg (fun z : R_67 prm => entry z.val 0 j) h1
    simpa [mk_zero] using this.symm
  | 1, _ =>
    obtain ⟨i, rfl⟩ := hg
    obtain ⟨p, q, hpq⟩ := lay1_not hx
    refine ⟨mk 1 q i, fun h0 => hpq ?_⟩
    rw [mul_assoc, mk_mul_mk, mul_one] at h0
    have h1 := sandwich (x * mk 1 q i) p i
    rw [← mul_assoc, mk_mul_mul_mk, one_mul, mk_mul_mk, mul_one, mk_eq_iff] at h1
    rw [mul_one] at h1
    rw [h1]
    exact h0.2 p i
  | 2, _ =>
    obtain rfl : g = 1 := hg
    exact ⟨1, by rwa [mul_one, mul_one]⟩

theorem hprime : ∀ k < 3, ∀ a b, (∀ r, Lay prm k (a * r * b)) → Lay prm k a ∨ Lay prm k b := by
  intro k hk a b hab
  match k, hk with
  | 0, _ =>
    by_contra hcon
    push Not at hcon
    obtain ⟨ha, hb⟩ := hcon
    obtain ⟨p, q, hpq⟩ := exists_entry_ne (ha : a ≠ 0)
    obtain ⟨s, t, hst⟩ := exists_entry_ne (hb : b ≠ 0)
    obtain ⟨c, hc⟩ : ∃ c, entry a.val p q * c * entry b.val s t ≠ 0 := by
      by_contra h
      push Not at h
      rcases B_prime _ _ h with h' | h'
      · exact hpq h'
      · exact hst h'
    have h1 := sandwich (a * mk c q s * b) p t
    rw [show mk 1 0 p * (a * mk c q s * b) * mk 1 t 0 = mk 1 0 p * a * mk c q s * b * mk 1 t 0 by
      noncomm_ring, mk_mul_mul_mk, mk_mul_mul_mk, one_mul, mul_one, mk_eq_iff] at h1
    have h0 : a * mk c q s * b = 0 := hab (mk c q s)
    rw [h0] at h1
    exact hc (h1.trans (by rfl))
  | 1, _ =>
    by_contra hcon
    push Not at hcon
    obtain ⟨ha, hb⟩ := hcon
    obtain ⟨p, q, hpq⟩ := lay1_not ha
    obtain ⟨s, t, hst⟩ := lay1_not hb
    have h1 := sandwich (a * mk 1 q s * b) p t
    rw [show mk 1 0 p * (a * mk 1 q s * b) * mk 1 t 0 = mk 1 0 p * a * mk 1 q s * b * mk 1 t 0 by
      noncomm_ring, mk_mul_mul_mk, mk_mul_mul_mk, one_mul, mul_one, mul_one, mk_eq_iff] at h1
    have h0 := (hab (mk 1 q s)).2 p t
    rw [← h1, map_mul] at h0
    exact mul_ne_zero hpq hst h0
  | 2, _ =>
    have h := lay2_iff.mp (hab 1)
    rw [mul_one, map_mul] at h
    rcases mul_eq_zero.mp h with h' | h'
    · exact Or.inl (lay2_iff.mpr h')
    · exact Or.inr (lay2_iff.mpr h')

end R_67.L

/-- **`RING_000067` is fully prime** (`PROP_000017`). -/
@[dart_ring_property]
theorem P_17_R_67 (prm : R_67.Param.{u}) : P_17 (R_67 prm) :=
  SocleDiv.p17_of_layers (n := 3) (P := R_67.L.Lay prm) (G := R_67.L.Gen prm) (fun _ h => h) trivial
    R_67.L.hspan_left R_67.L.hmin_left R_67.L.hreach R_67.L.hprime

end DartLean
