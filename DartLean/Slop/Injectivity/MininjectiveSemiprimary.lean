module

public import DartLean.Slop.Injectivity.SimpleInjectiveGoldieQF
public import DartLean.Slop.Radicals.CampsDicksWF
public import DartLean.Slop.Injectivity.NYTheorem422

@[expose] public section

universe u

namespace DartLean

/-! # Mininjective rings with ACC on annihilators and essential socle are semiprimary

Liang Shen and Jianlong Chen, *A Note on Quasi-Frobenius Rings*, arXiv:math/0504068 (2005),
Lemma 2.11 and Theorem 2.15, stated left-handedly (the mirror of the paper).

* `exists_lAnn_lt` — for `a ∉ J` there is `c` with `l(a) < l(a - a c a)`: `l(a)` is not essential
  (Mewborn–Winton), so some minimal left ideal `R b` meets `l(a)` trivially; then `R b a ≅ R b` is
  minimal, and mininjectivity extends `b a ↦ b` to right multiplication by `c`, so `b = b a c`.
* `exists_sub_mem_jacobson` — `R ⧸ J` is von Neumann regular (well-founded induction on `l(a)`
  with the identity `a - a[c + (1-ca)d(1-ac)]a = a₁ - a₁ d a₁`, `a₁ = a - a c a`).
* `P_83_left` — every left-regular element is a unit (a short route replacing the paper's appeal to
  Lanski's lemma): `a - a x a ∈ J` and `Sl J = 0` force `Sl (1 - a x) = 0`, so `1 - a x ∈ J`.
* `isSemiprimaryRing` — Camps–Dicks (`P_89.left ∧ P_83.left ⟹` semilocal) + `J` nilpotent.
* `P_19_of_P_107_left` — with simple-injectivity, Theorem 2.15: QF.
-/

namespace MinInjSemiprimary

open MinInjKasch SimpleInjectiveQF

variable {R : Type u} [Ring R]

/-- **Shen–Chen, proof of Lemma 2.11 (mirrored)**: in a left mininjective ring with ACC on left
annihilators and essential left socle, every `a ∉ J` has some `c` with `l(a) < l(a - a c a)`. -/
theorem exists_lAnn_lt (hmi : P_179.left R) (h89 : P_89.left R) (h101 : P_101.left R) {a : R}
    (ha : a ∉ Ring.jacobson R) :
    ∃ c : R, CampsDicks.lAnn a < CampsDicks.lAnn (a - a * c * a) := by
  have hne : ¬ IsEssential (leftAnnihilator ({a} : Set R)) := fun h =>
    ha (mem_jacobson_of_isEssential h89 h)
  simp only [IsEssential, not_forall, not_not] at hne
  obtain ⟨K, hK0, hK⟩ := hne
  obtain ⟨U, hUK, hU⟩ := exists_isSimpleModule_le_of_le_isSemisimpleModule
    (isSemisimpleModule_socle R) (inf_le_left : Ring.socle R ⊓ K ≤ Ring.socle R) (h101 K hK0)
  have hUat : IsAtom U := isSimpleModule_iff_isAtom.mp hU
  obtain ⟨b, hbU, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hUat.1
  have hbK : b ∈ K := (hUK hbU).2
  have hbat : IsAtom (Ideal.span ({b} : Set R)) := by
    rwa [(hUat.le_iff.mp ((Ideal.span_singleton_le_iff_mem _).mpr hbU)).resolve_left
      (span_singleton_ne_bot hb0)]
  -- `R b` meets `l(a)` trivially
  have hkill : ∀ x : R, x * b * a = 0 → x * b = 0 := fun x hx => by
    have hmem : x * b ∈ leftAnnihilator ({a} : Set R) ⊓ K :=
      ⟨by simpa [mem_leftAnnihilator] using hx, K.smul_mem x hbK⟩
    rw [hK] at hmem
    exact (Submodule.mem_bot R).mp hmem
  have hba : b * a ≠ 0 := fun h => hb0 (by simpa using hkill 1 (by simpa using h))
  have hbaat : IsAtom (Ideal.span ({b * a} : Set R)) := by
    refine isAtom_span_of_forall hba fun y hy => ?_
    have hyb : y * b ≠ 0 := fun h => hy (by rw [← mul_assoc, h, zero_mul])
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp
      (mem_span_of_isAtom hbat (Ideal.mul_mem_left _ y (Ideal.subset_span rfl)) hyb)
    exact ⟨c, by rw [← mul_assoc y, ← mul_assoc, hc]⟩
  obtain ⟨c, hc⟩ := exists_eq_mul_of_P_179 hmi (b * a) b hbaat fun x hx => hkill x (by rw [mul_assoc]; exact hx)
  refine ⟨c, lt_of_le_of_ne (fun x hx => ?_) fun heq => ?_⟩
  · rw [CampsDicks.mem_lAnn] at hx ⊢
    rw [mul_sub, hx, ← mul_assoc, ← mul_assoc, hx, zero_mul, zero_mul, sub_zero]
  · have hb : b ∈ CampsDicks.lAnn (a - a * c * a) := by
      rw [CampsDicks.mem_lAnn, mul_sub, ← mul_assoc, ← mul_assoc, ← hc, sub_self]
    rw [← heq, CampsDicks.mem_lAnn] at hb
    exact hba hb

/-- **`R ⧸ J` is von Neumann regular** (Shen–Chen Lemma 2.11, mirrored): every `a` has `x` with
`a - a x a ∈ J`. -/
theorem exists_sub_mem_jacobson (hmi : P_179.left R) (h89 : P_89.left R) (h101 : P_101.left R)
    (a : R) : ∃ x : R, a - a * x * a ∈ Ring.jacobson R := by
  induction a using (CampsDicks.wellFounded_lAnn_gt h89).induction with
  | _ a ih =>
    by_cases ha : a ∈ Ring.jacobson R
    · exact ⟨0, by simpa using ha⟩
    obtain ⟨c, hc⟩ := exists_lAnn_lt hmi h89 h101 ha
    obtain ⟨d, hd⟩ := ih _ hc
    refine ⟨c + (1 - c * a) * d * (1 - a * c), ?_⟩
    convert hd using 1
    noncomm_ring

/-- **Left-regular elements are units** in a left mininjective ring with ACC on left annihilators
and essential left socle. -/
theorem P_83_left (hmi : P_179.left R) (h89 : P_89.left R) (h101 : P_101.left R) :
    P_83.left R := by
  intro a ha
  have : IsDedekindFiniteMonoid R := T_151 (NY422.orthogonallyFinite_of_p89_left h89)
  obtain ⟨x, hx⟩ := exists_sub_mem_jacobson hmi h89 h101 a
  have hsoc : Ring.socle R ≤ leftAnnihilator ({1 - a * x} : Set R) := fun s hs => by
    have h0 := socle_mul_eq_zero hmi hx hs
    have : s * (1 - a * x) * a = 0 := by rw [← h0]; noncomm_ring
    simpa [mem_leftAnnihilator] using ha _ this
  have hJ := mem_jacobson_of_isEssential h89 (IsEssential.mono hsoc h101)
  have hu : IsUnit (a * x) := by
    simpa using TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hJ (-1)
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  exact IsUnit.of_mul_eq_one (x * w) (by rw [← mul_assoc, hw])

/-- **Shen–Chen Lemma 2.11 (mirrored)**: a left mininjective ring with ACC on left annihilators and
essential left socle is semiprimary. -/
theorem isSemiprimaryRing (hmi : P_179.left R) (h89 : P_89.left R) (h101 : P_101.left R) :
    IsSemiprimaryRing R :=
  ⟨CampsDicks.isSemisimpleRing_quotient_jacobson_of_P89_P83 h89 (P_83_left hmi h89 h101),
    isNilpotent_jacobson hmi h89 h101⟩

/-- **Shen–Chen Theorem 2.15 (mirrored)**: a left simple-injective ring with ACC on left
annihilators and essential left socle is quasi-Frobenius. -/
theorem P_19_of_P_107_left (h107 : P_107.left R) (h89 : P_89.left R) (h101 : P_101.left R) :
    P_19 R := by
  have hsp := isSemiprimaryRing (P_179_left_of_P_107 h107) h89 h101
  refine P_19_of_P_107_left_of_P_24 h107 h89 h101 ?_
  change IsArtinianRing (R ⧸ Ring.jacobson R)
  infer_instance

end MinInjSemiprimary

end DartLean
