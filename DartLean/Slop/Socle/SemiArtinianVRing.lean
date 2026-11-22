module

public import DartLean.Slop.Socle.LoewySeries
public import DartLean.Slop.Socle.VRing
public import DartLean.Slop.RingProperties.P_75.Def


@[expose] public section

universe u

namespace DartLean

/-! # Semi-Artinian rings all of whose factor rings are semiprime are von Neumann regular

Tuganbaev, *Rings Close to Regular*, Lemma 22.3(5) (via 22.2 and Prop. 7.14(1)): a ring that is
semi-Artinian on one side and a V-ring on one side is von Neumann regular.

* `FactorSemiprime R`: every factor ring `R ⧸ I` (`I` two-sided) is semiprime, elementwise:
  `a R a ⊆ I ⟹ a ∈ I`.  This is left–right symmetric (`FactorSemiprime.mulOpposite`, `.of_mulOpposite`).
* A left V-ring is `FactorSemiprime` (`factorSemiprime_of_vRing`): if `a ∉ I`, a maximal left
  ideal `𝔪 ⊇ I` misses `a` (Villamayor), `1 = m + s a`, and `a = a m + a s a ∈ 𝔪`.
* `isVonNeumannRegular_of_factorSemiprime_of_P_177_left`: Loewy induction
  (`semiArtinian_induction`) on "every element of `I` is regular".  One layer up from a proper
  two-sided `I`, `A = R ⧸ I` is semiprime and semi-Artinian, so its socle is nonzero and regular
  (Brauer, `exists_mul_mul_self_of_mem_socle`); Goodearl's Lemma 1.3 lifts regularity modulo
  the regular ideal `I`. -/

variable {R : Type u} [Ring R]

/-- Every factor ring by a two-sided ideal is semiprime (elementwise). -/
def FactorSemiprime (R : Type u) [Ring R] : Prop :=
  ∀ I : Ideal R, I.IsTwoSided → ∀ a : R, (∀ r : R, a * r * a ∈ I) → a ∈ I

open MulOpposite in
/-- `FactorSemiprime` passes to the opposite ring. -/
theorem FactorSemiprime.mulOpposite (h : FactorSemiprime R) : FactorSemiprime Rᵐᵒᵖ := by
  intro I' hI' a ha
  let I : Ideal R :=
    { carrier := {x | op x ∈ I'}
      add_mem' := fun ha hb => by simpa using I'.add_mem ha hb
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        change op (c * x) ∈ I'
        rw [op_mul]
        exact Ideal.mul_mem_right (op c) I' hx }
  have hI2 : I.IsTwoSided := ⟨fun {x} b hx => by
    change op (x * b) ∈ I'
    rw [op_mul]
    exact I'.smul_mem (op b) hx⟩
  have := h I hI2 a.unop fun r => by
    change op (a.unop * r * a.unop) ∈ I'
    simpa [mul_assoc] using ha (op r)
  exact this

open MulOpposite in
/-- `FactorSemiprime` descends from the opposite ring. -/
theorem FactorSemiprime.of_mulOpposite (h : FactorSemiprime Rᵐᵒᵖ) : FactorSemiprime R := by
  intro I hI a ha
  let I' : Ideal Rᵐᵒᵖ :=
    { carrier := {x | x.unop ∈ I}
      add_mem' := fun ha hb => by simpa using I.add_mem ha hb
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        change (c * x).unop ∈ I
        rw [unop_mul]
        exact Ideal.mul_mem_right c.unop I hx }
  have hI2 : I'.IsTwoSided := ⟨fun {x} b hx => by
    change (x * b).unop ∈ I
    rw [unop_mul]
    exact I.mul_mem_left b.unop hx⟩
  have := h I' hI2 (op a) fun r => by
    change (op a * r * op a).unop ∈ I
    simpa [mul_assoc] using ha r.unop
  exact this

/-- **A left V-ring has all factor rings semiprime** (in fact semiprimitive; Tuganbaev 22.2). -/
theorem factorSemiprime_of_vRing (hV : P_75.left R) : FactorSemiprime R := by
  intro I hI a ha
  by_contra haI
  obtain ⟨𝔪, hmax, hle, hnot⟩ := exists_isMaximal_notMem_of_vRing hV I haI
  have htop : 𝔪 ⊔ Ideal.span {a} = ⊤ := by
    refine hmax.out.2 _ (lt_of_le_of_ne le_sup_left fun h => hnot ?_)
    rw [h]
    exact Ideal.mem_sup_right (Ideal.subset_span rfl)
  obtain ⟨m, hm, x, hx, hsum⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : (1 : R) ∈ _)
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  refine hnot ?_
  have hexp : a = a * m + a * s * a := by
    have h2 : a * (m + s * a) = a * 1 := by rw [hsum]
    rw [mul_add, mul_one, ← mul_assoc] at h2
    exact h2.symm
  rw [hexp]
  exact 𝔪.add_mem (𝔪.mul_mem_left a hm) (hle (ha s))

/-- **Left semi-Artinian `+` every factor ring semiprime `⟹` von Neumann regular.** -/
theorem isVonNeumannRegular_of_factorSemiprime_of_P_177_left (hsp : FactorSemiprime R)
    (hsa : P_177.left R) : IsVonNeumannRegular R := by
  have key : ∀ z ∈ (⊤ : Ideal R), ∃ c : R, z * c * z = z := by
    refine semiArtinian_induction (fun I => ∀ z ∈ I, ∃ c : R, z * c * z = z)
      (fun z hz => ⟨0, by simp [(Submodule.mem_bot R).mp hz]⟩)
      (fun c hne hdir hc z hz => ?_) (fun I hI2 hIC hItop => ?_)
    · obtain ⟨J, hJc, hzJ⟩ := (Submodule.mem_sSup_of_directed hne hdir).mp hz
      exact (hc J hJc).2 z hzJ
    · have _ : I.IsTwoSided := hI2
      set A := R ⧸ I
      set f : R →+* A := Ideal.Quotient.mk I with hf
      have hsurj : Function.Surjective f := Ideal.Quotient.mk_surjective
      have _ : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr hItop
      have hsaA : P_177.left A := p177_quotient I hsa
      -- `A` is semiprime
      have hsemiA : ∀ a : A, (∀ r : A, a * r * a = 0) → a = 0 := by
        intro a ha
        obtain ⟨a, rfl⟩ := hsurj a
        refine (Ideal.Quotient.eq_zero_iff_mem).mpr (hsp I hI2 a fun r => ?_)
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        simpa [map_mul] using ha (f r)
      refine ⟨Ideal.comap f (Ring.socle A), ?_, inferInstance, fun z hz => ?_⟩
      · refine lt_of_le_of_ne (fun x hx => ?_) fun hcon =>
          socle_ne_bot_of_semiArtinian hsaA ?_
        · have hx0 : f x = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hx
          rw [Ideal.mem_comap, hx0]
          exact (Ring.socle A).zero_mem
        · rw [← Ideal.map_comap_of_surjective f hsurj (Ring.socle A), ← hcon, hf,
            Ideal.map_quotient_self]
      · obtain ⟨c', hc'⟩ := exists_mul_mul_self_of_mem_socle hsemiA (Ideal.mem_comap.mp hz)
        obtain ⟨c, rfl⟩ := hsurj c'
        have hu : z - z * c * z ∈ I := by
          rw [← Ideal.Quotient.eq_zero_iff_mem]
          have : f (z * c * z) = f z := by simpa [map_mul] using hc'
          rw [map_sub, this, sub_self]
        obtain ⟨w, hw⟩ := hIC _ hu
        refine ⟨c + (1 - c * z) * w * (1 - z * c), ?_⟩
        have expand : z * (c + (1 - c * z) * w * (1 - z * c)) * z
            = z * c * z + (z - z * c * z) * w * (z - z * c * z) := by noncomm_ring
        rw [expand, hw]
        noncomm_ring
  exact fun z => ⟨_, (key z Submodule.mem_top).choose_spec.symm⟩

end DartLean
