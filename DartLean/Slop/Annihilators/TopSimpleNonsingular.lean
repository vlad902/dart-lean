module

public import DartLean.Slop.Socle.TopSimpleSocleHelpers
public import DartLean.RingProperties.P_4.Def
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective


@[expose] public section

universe u

namespace DartLean

/-! # Top simple, left nonsingular rings (T_100830, T_100831)

* `TopSimpleNonsingular.exists_isIdempotentElem_mem_socle`: a left nonsingular ring with nonzero
  left socle has a nonzero idempotent `e` with `R e` a minimal left ideal.  Pick `0 ≠ y` in a
  minimal left ideal `L`; `l(y)` is not essential, so `R c ∩ l(y) = 0` for some `c ≠ 0`; then
  `c y ≠ 0`, `y = s c y`, and `e = s c` is idempotent with `e y = y`.  A nonzero `k = t e ∈ R e`
  has `k y ≠ 0`, so `y = u k y` and `e - u k ∈ R c ∩ l(y) = 0`: `R e` is minimal.
* `TopSimpleNonsingular.isSemisimpleRing`: if moreover `R ⧸ J(R)` is simple, `e ∉ J(R)` generates
  `R` as a two-sided ideal (`1 = ∑ sᵢ e tᵢ`), so `1` lies in the two-sided left socle and `R` is
  semisimple.
-/

namespace TopSimpleNonsingular

variable {R : Type u} [Ring R]

/-- **A left nonsingular ring with nonzero left socle has a nonzero idempotent in its socle.** -/
theorem exists_isIdempotentElem_mem_socle (hns : IsLeftNonsingular R)
    (hS : Ring.socle R ≠ ⊥) : ∃ e : R, IsIdempotentElem e ∧ e ≠ 0 ∧ e ∈ Ring.socle R := by
  -- A minimal left ideal `L` and `0 ≠ y ∈ L`.
  obtain ⟨L, hLs, hL0⟩ : ∃ L : Ideal R, IsSimpleModule R L ∧ L ≠ ⊥ := by
    by_contra h
    push Not at h
    exact hS (by rw [Ring.socle_def]; exact sSup_eq_bot.mpr fun L hL => h L hL)
  have hgen : ∀ z ∈ L, z ≠ 0 → ∀ w ∈ L, ∃ s : R, w = s * z := by
    intro z hz hz0 w hw
    have hne : Submodule.span R {(⟨z, hz⟩ : L)} ≠ ⊥ := by
      rw [Ne, Submodule.span_singleton_eq_bot]
      exact fun h => hz0 (congrArg Subtype.val h)
    have htop := (eq_bot_or_eq_top (Submodule.span R {(⟨z, hz⟩ : L)})).resolve_left hne
    have hmem : (⟨w, hw⟩ : L) ∈ Submodule.span R {(⟨z, hz⟩ : L)} := htop ▸ Submodule.mem_top
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hmem
    exact ⟨s, (congrArg Subtype.val hs).symm⟩
  obtain ⟨y, hyL, hy0⟩ := (Submodule.ne_bot_iff L).mp hL0
  -- `l(y)` is not essential: `R c ∩ l(y) = 0` with `c ≠ 0`.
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
  -- `R e` is a minimal left ideal.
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
        have : (s - u * t * s) * c * y = s * c * y - u * (t * e * y) := by rw [he]; noncomm_ring
        rw [this, ← he, hey, ← hu, sub_self]
      rw [sub_mul, sub_eq_zero] at h0
      calc e = s * c := he
        _ = u * t * s * c := h0
        _ = u * (t * e) := by rw [he]; noncomm_ring
    apply hB.not_ge
    rw [Ideal.span_singleton_le_iff_mem, heq]
    exact B.smul_mem u hkB
  refine ⟨e, hidem, he0, TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr hatom)
    (Ideal.mem_span_singleton_self e)⟩

/-- **Top simple ∧ left nonsingular ∧ nonzero left socle ⟹ semisimple.** -/
theorem isSemisimpleRing (h29 : P_29 R) (hns : IsLeftNonsingular R) (hS : Ring.socle R ≠ ⊥) :
    IsSemisimpleRing R := by
  obtain ⟨e, he, he0, heS⟩ := exists_isIdempotentElem_mem_socle hns hS
  have heJ : e ∉ Ring.jacobson R := fun h => he0 (eq_zero_of_isIdempotentElem_of_mem_jacobson he h)
  obtain ⟨n, s, t, hst⟩ := exists_sum_mul_mul_eq_one_of_P_29 h29 heJ
  have h1 : (1 : R) ∈ Ring.socle R := by
    rw [← hst]
    refine Ideal.sum_mem _ fun i _ => ?_
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ heS)
  have htop : Ring.socle R = ⊤ := (Ideal.eq_top_iff_one _).mpr h1
  exact TauCeti.socle_eq_top_iff.mp htop

/-- **Top simple ∧ left nonsingular ∧ nonzero left socle ⟺ simple Artinian.** -/
theorem P_4_iff : P_29 R ∧ IsLeftNonsingular R ∧ Ring.socle R ≠ ⊥ ↔ P_4 R := by
  constructor
  · rintro ⟨h29, hns, hS⟩
    have := isSemisimpleRing h29 hns hS
    have hJ : Ring.jacobson R = ⊥ := IsSemisimpleRing.jacobson_eq_bot R
    have h29' : IsSimpleRing (R ⧸ Ring.jacobson R) := h29
    refine ⟨?_, inferInstance⟩
    exact IsSimpleRing.of_ringEquiv ((Ideal.quotEquivOfEq hJ).trans (RingEquiv.quotientBot R)) h29'
  · rintro ⟨hs, ha⟩
    have : IsSemisimpleRing R := IsSimpleRing.isSemisimpleRing_iff_isArtinianRing.mpr ha
    have hJ : Ring.jacobson R = ⊥ := IsSemisimpleRing.jacobson_eq_bot R
    refine ⟨?_, isLeftNonsingular_of_isSemisimpleRing, ?_⟩
    · change IsSimpleRing (R ⧸ Ring.jacobson R)
      exact IsSimpleRing.of_ringEquiv
        ((RingEquiv.quotientBot R).symm.trans (Ideal.quotEquivOfEq hJ.symm)) hs
    · rw [show Ring.socle R = ⊤ from TauCeti.socle_eq_top]
      exact top_ne_bot

/-- **Top simple ∧ left nonsingular ⟹ left simple-injective.**  Zero left socle makes it vacuous;
otherwise `R` is semisimple, hence self-injective. -/
theorem P_107_left (h29 : P_29 R) (hns : IsLeftNonsingular R) : P_107.left R := by
  by_cases hS : Ring.socle R = ⊥
  · exact P_107_left_of_socle_eq_bot hS
  · have := isSemisimpleRing h29 hns hS
    exact P_107_left_of_P_80_left (Module.injective_of_isSemisimpleRing R R)

end TopSimpleNonsingular

end DartLean
