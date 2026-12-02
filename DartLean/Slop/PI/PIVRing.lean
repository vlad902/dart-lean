module

public import DartLean.Slop.Socle.SemiArtinianVRing
public import DartLean.Slop.Socle.VRingSimpleInjective
public import DartLean.Slop.Socle.MarkovMaxPIPiRegular
public import DartLean.Slop.RingTheorems.T_640
public import DartLean.Slop.RingTheorems.T_387


@[expose] public section

universe u

namespace DartLean

/-! # V-rings, PI rings and semi-Artinian regular rings

Shared lemmas for T_100316/T_100317 (Tuganbaev, *Rings whose nonzero modules have maximal submodules*,
J. Math. Sci. **109** (2002), 6.9 and Remark 2.29).

* `PIVRing.isVonNeumannRegular_of_factorSemiprime_of_forall_isPrimeIdeal` — **Fisher–Snider,
  Cor. 1.3** (J. W. Fisher and R. L. Snider, *On the von Neumann regularity of rings with regular
  prime factor rings*, Pacific J. Math. **54** (1974) 135–144): if every factor ring is semiprime
  and every prime factor ring is regular, the ring is regular.
* `PIVRing.isVonNeumannRegular_of_P_51_of_P_75_left` — a PI left V-ring is regular (left V ⟹ left
  max ⟹ (PI) strongly π-regular, so prime factors are simple Artinian; then Fisher–Snider).
* `PIVRing.P_75_left_of_P_51_of_isVonNeumannRegular` — a regular PI ring is a left V-ring: for a
  maximal left ideal `J`, `R ⧸ ann(R ⧸ J)` is simple Artinian (Kaplansky), so a map from a left
  ideal `L` to `R ⧸ J` factors through the summand `L̄` of `R ⧸ P`, using `P ∩ L = P L`
  (regularity).  Villamayor's criterion finishes.
* `PIVRing.P_177_right_of_factorSemiprime_of_P_177_left` — if every factor ring is semiprime
  (e.g. `R` regular), left semi-Artinian implies right semi-Artinian.  Loewy induction: one layer
  up, the left socle of a semiprime ring is a sum of minimal left ideals `A e`, and every nonzero
  `b e x` generates the minimal right ideal `b e A` (`eAe` is a division ring).
-/

variable {R : Type u} [Ring R]

namespace PIVRing

open _root_.TwoSidedIdeal MulOpposite

/-! ## Fisher–Snider, Corollary 1.3 -/

/-- `a` is von Neumann regular modulo the two-sided ideal `I`. -/
def RegMod (a : R) (I : TwoSidedIdeal R) : Prop := ∃ x : R, a - a * x * a ∈ I

/-- **Fisher–Snider, Cor. 1.3.** If every factor ring of `R` is semiprime and every element is
regular modulo every prime two-sided ideal, then `R` is von Neumann regular. -/
theorem isVonNeumannRegular_of_factorSemiprime_of_forall_isPrimeIdeal (hsp : FactorSemiprime R)
    (h : ∀ P : TwoSidedIdeal R, IsPrimeIdeal P → ∀ a : R, RegMod a P) :
    IsVonNeumannRegular R := by
  intro a
  by_contra hno
  push Not at hno
  set S : Set (TwoSidedIdeal R) := {I | ¬ RegMod a I} with hS
  have hbot : (⊥ : TwoSidedIdeal R) ∈ S := by
    rintro ⟨x, hx⟩
    exact hno x (sub_eq_zero.mp ((TwoSidedIdeal.mem_bot R).mp hx))
  have hbound : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
    intro c hcS hchain
    rcases c.eq_empty_or_nonempty with rfl | ⟨I₀, hI₀⟩
    · exact ⟨⊥, hbot, by simp⟩
    · refine ⟨TwoSidedIdeal.mk' {y : R | ∃ I ∈ c, y ∈ I} ⟨I₀, hI₀, I₀.zero_mem⟩ ?_ ?_ ?_ ?_,
        ?_, ?_⟩
      · rintro y z ⟨I, hI, hy⟩ ⟨J, hJ, hz⟩
        rcases hchain.total hI hJ with h | h
        · exact ⟨J, hJ, add_mem (h hy) hz⟩
        · exact ⟨I, hI, add_mem hy (h hz)⟩
      · rintro y ⟨I, hI, hy⟩
        exact ⟨I, hI, neg_mem hy⟩
      · rintro y z ⟨I, hI, hz⟩
        exact ⟨I, hI, I.mul_mem_left _ _ hz⟩
      · rintro y z ⟨I, hI, hy⟩
        exact ⟨I, hI, I.mul_mem_right _ _ hy⟩
      · rintro ⟨x, hmem⟩
        rw [TwoSidedIdeal.mem_mk'] at hmem
        obtain ⟨I, hI, hmem⟩ := hmem
        exact hcS hI ⟨x, hmem⟩
      · intro z hz y hy
        rw [TwoSidedIdeal.mem_mk']
        exact ⟨z, hz, hy⟩
  obtain ⟨P, hPS, hPmax⟩ := zorn_le₀ S hbound
  refine hPS (h P ⟨?_, ?_⟩ a)
  · rintro rfl
    exact hPS ⟨0, TwoSidedIdeal.mem_top R⟩
  · intro a' b' hab
    by_contra hcon
    rw [not_or] at hcon
    have hgood : ∀ z : R, z ∉ P → RegMod a (span ((P : Set R) ∪ {z})) := by
      intro z hz
      by_contra hc
      have hle : P ≤ span ((P : Set R) ∪ {z}) := by
        rw [TwoSidedIdeal.le_iff]
        exact fun w hw ↦ TwoSidedIdeal.subset_span (Set.subset_union_left hw)
      exact hz (hPmax hc hle (TwoSidedIdeal.subset_span (by simp)))
    obtain ⟨x, hx⟩ := hgood a' hcon.1
    obtain ⟨y, hy⟩ := hgood b' hcon.2
    set w := a - a * (x + y - x * a * y) * a with hw
    have hw1 : w = (a - a * x * a) * (1 - y * a) := by rw [hw]; noncomm_ring
    have hw2 : w = (1 - a * x) * (a - a * y * a) := by rw [hw]; noncomm_ring
    have hwP : w ∈ P := by
      have := hsp P.asIdeal inferInstance w fun r => by
        rw [TwoSidedIdeal.mem_asIdeal]
        have hmem := mul_mem_of_mem_span P hab w (by rw [hw1]; exact mul_mem_right _ _ _ hx)
          (r * w) (by rw [hw2, ← mul_assoc]; exact mul_mem_left _ _ _ hy)
        simpa [mul_assoc] using hmem
      exact (TwoSidedIdeal.mem_asIdeal).mp this
    exact hPS ⟨x + y - x * a * y, hwP⟩

/-! ## PI left V-rings are regular -/

/-- **A PI left V-ring is von Neumann regular** (Armendariz–Fisher; Tuganbaev 2002, 6.9). -/
theorem isVonNeumannRegular_of_P_51_of_P_75_left (hPI : P_51 R) (hV : P_75.left R) :
    IsVonNeumannRegular R := by
  have h46 : P_46 R := T_125 (T_640_of_P_51_left hPI (T_387 hV))
  have hps := MarkovMaxPI.primesSimple_of_P_46 h46 hPI
  refine isVonNeumannRegular_of_factorSemiprime_of_forall_isPrimeIdeal
    (factorSemiprime_of_vRing hV) fun P hP a => ?_
  obtain ⟨hnt, h9⟩ := MarkovMaxPI.quotient_of_isPrimeIdeal hP
  have := hnt
  obtain ⟨-, hart⟩ := MarkovMaxPI.P_4_of_primesSimple hps hPI P.ringCon.mk'
    P.ringCon.mk'_surjective h9
  have : IsSimpleRing P.ringCon.Quotient :=
    hps _ P.ringCon.mk' P.ringCon.mk'_surjective hnt h9
  have : IsSemisimpleRing P.ringCon.Quotient :=
    IsSimpleRing.isSemisimpleRing_iff_isArtinianRing.mpr hart
  obtain ⟨y, hy⟩ := isVonNeumannRegular_of_isSemisimpleRing _ (P.ringCon.mk' a)
  obtain ⟨y, rfl⟩ := P.ringCon.mk'_surjective y
  refine ⟨y, ?_⟩
  rw [← MarkovMaxPI.mk'_eq_zero_iff, map_sub, map_mul, map_mul, ← hy, sub_self]

/-! ## Regular PI rings are left V-rings -/

/-- For a PI ring and a maximal left ideal `J`, `R ⧸ ann(R ⧸ J)` is semisimple (Kaplansky). -/
theorem isSemisimpleRing_quotient_annihilator (hPI : P_51 R) (J : Ideal R) (hJ : J.IsMaximal) :
    IsSemisimpleRing (R ⧸ Module.annihilator R (R ⧸ J)) := by
  let A := R ⧸ Module.annihilator R (R ⧸ J)
  let _ : Module A (R ⧸ J) := Module.quotientAnnihilator
  have hsR : IsSimpleModule R (R ⧸ J) := (isSimpleModule_iff_isCoatom).mpr hJ.out
  have hs : IsSimpleModule A (R ⧸ J) := by
    have : RingHomSurjective (Ideal.Quotient.mk (Module.annihilator R (R ⧸ J))) :=
      ⟨Ideal.Quotient.mk_surjective⟩
    exact (LinearMap.isSimpleModule_iff_of_bijective
      (Module.isTorsionBySet_annihilator R (R ⧸ J)).semilinearMap Function.bijective_id).mp hsR
  have hfaith : FaithfulSMul A (R ⧸ J) := by
    refine ⟨fun {a b} hab => ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    refine Ideal.Quotient.eq.mpr (Module.mem_annihilator.mpr fun m => ?_)
    have := hab m
    change a • m = b • m at this
    rw [sub_smul, this, sub_self]
  have h74 : P_74.left A := ⟨R ⧸ J, inferInstance, inferInstance, hs, hfaith⟩
  have h51 : P_51 A := P_51_of_surjective _ Ideal.Quotient.mk_surjective hPI
  obtain ⟨hsimple, hart⟩ := Kaplansky.P_4_of_P_74_of_P_51 h74 h51
  exact IsSimpleRing.isSemisimpleRing_iff_isArtinianRing.mpr hart

/-- If every simple cyclic module has a semisimple annihilator quotient, a von Neumann regular
ring is a left V ring (Goodearl, Proposition 6.18). -/
theorem P_75_left_of_semisimple_annihilator_quotients (hreg : IsVonNeumannRegular R)
    (hss : ∀ J : Ideal R, J.IsMaximal → IsSemisimpleRing (R ⧸ Module.annihilator R (R ⧸ J))) :
    P_75.left R := by
  intro M _ _
  refine sInf_coatoms_eq_bot_of_baer_quotient (fun J hJ => ?_) M
  set P := Module.annihilator R (R ⧸ J)
  have := hss J hJ
  intro L g
  set mk := Ideal.Quotient.mk P with hmk
  obtain ⟨e, he, hspan⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (Ideal.map mk L)
  have heL : e ∈ Ideal.map mk L := hspan ▸ Ideal.mem_span_singleton_self e
  obtain ⟨l₀, hl₀, rfl⟩ :=
    (Ideal.mem_map_iff_of_surjective mk Ideal.Quotient.mk_surjective).mp heL
  refine ⟨LinearMap.toSpanSingleton R _ (g ⟨l₀, hl₀⟩), fun x hx => ?_⟩
  -- `x - x l₀ ∈ P`
  have hxP : x - x * l₀ ∈ P := by
    have hmx : mk x ∈ Ideal.span {mk l₀} := hspan ▸ Ideal.mem_map_of_mem mk hx
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmx
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← hmk, map_sub, map_mul, ← hc, mul_assoc, he.eq,
      sub_self]
  -- `g` kills `P ∩ L`
  set z : L := ⟨x, hx⟩ - x • ⟨l₀, hl₀⟩ with hz
  have hzval : (z : R) = x - x * l₀ := by simp [hz]
  have hgz : g z = 0 := by
    obtain ⟨y, hy⟩ := hreg (z : R)
    have hzy : (z : R) * y ∈ P := Ideal.mul_mem_right _ _ (hzval ▸ hxP)
    have hzz : ((z : R) * y) • z = z := Subtype.ext (by
      rw [Submodule.coe_smul, smul_eq_mul]; exact hy.symm)
    rw [← hzz, map_smul]
    exact Module.mem_annihilator.mp hzy _
  have hsplit : (⟨x, hx⟩ : L) = z + x • ⟨l₀, hl₀⟩ := by rw [hz, sub_add_cancel]
  rw [hsplit, map_add, hgz, zero_add, map_smul, LinearMap.toSpanSingleton_apply]

/-- **A von Neumann regular PI ring is a left V-ring.** -/
theorem P_75_left_of_P_51_of_isVonNeumannRegular (hPI : P_51 R)
    (hreg : IsVonNeumannRegular R) : P_75.left R :=
  P_75_left_of_semisimple_annihilator_quotients hreg
    (isSemisimpleRing_quotient_annihilator hPI)

/-! ## Left semi-Artinian ⟹ right semi-Artinian when all factor rings are semiprime -/

/-- In a semiprime ring, if `R ∙ e` is a minimal left ideal (`e` idempotent), then `b e A` is a
minimal right ideal or zero: every nonzero `b e r` regenerates `b e` on the right. -/
theorem exists_eq_mul_of_isAtom {A : Type*} [Ring A]
    (hsemi : ∀ a : A, (∀ r : A, a * r * a = 0) → a = 0) {e : A} (he : IsIdempotentElem e)
    (hI : IsAtom (Ideal.span ({e} : Set A))) (b r : A) (hr : b * e * r ≠ 0) :
    ∃ t : A, b * e = b * e * r * t := by
  have her : e * r ≠ 0 := fun h => hr (by rw [mul_assoc, h, mul_zero])
  obtain ⟨s, hs⟩ : ∃ s, e * r * s * (e * r) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact her (hsemi _ hc)
  have hne : e * (r * s) * e ≠ 0 := fun h => hs (by
    rw [show e * r * s * (e * r) = e * (r * s) * e * r by noncomm_ring, h, zero_mul])
  obtain ⟨c, -, hc⟩ := exists_corner_inverse he hI hne
  refine ⟨s * e * (e * c * e), ?_⟩
  calc b * e = b * (e * (r * s) * e * (e * c * e)) := by rw [hc]
    _ = b * e * r * (s * e * (e * c * e)) := by noncomm_ring

/-- **If every factor ring is semiprime, left semi-Artinian implies right semi-Artinian.**
(For regular rings this is the classical left–right symmetry of the Loewy series.) -/
theorem P_177_right_of_factorSemiprime_of_P_177_left (hsp : FactorSemiprime R)
    (hsa : P_177.left R) : P_177.right R := by
  intro N hN
  set G : Prop := ∃ M : Ideal Rᵐᵒᵖ, N ≤ M ∧ M ≠ N ∧
    ∀ M' : Ideal Rᵐᵒᵖ, N ≤ M' → M' ≤ M → M' = N ∨ M' = M with hG
  -- an element generating a simple right module modulo `N` gives the cover
  have hcover : ∀ y : R, op y ∉ N →
      (∀ r : R, op (y * r) ∉ N → ∃ t : R, op (y - y * r * t) ∈ N) → G := by
    intro y hy hsimp
    refine ⟨N ⊔ Ideal.span {op y}, le_sup_left, fun h => hy (h ▸ Ideal.mem_sup_right
      (Ideal.mem_span_singleton_self _)), fun M' hNM' hM'M => ?_⟩
    by_cases hM'N : M' ≤ N
    · exact Or.inl (le_antisymm hM'N hNM')
    · right
      refine le_antisymm hM'M (sup_le hNM' ?_)
      obtain ⟨z, hzM', hzN⟩ := Set.not_subset.mp hM'N
      obtain ⟨n, hn, m, hm, rfl⟩ := Submodule.mem_sup.mp (hM'M hzM')
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hm
      have hcy : op (y * c.unop) = c * op y := by simp
      have hyr : op (y * c.unop) ∉ N := fun h => hzN (N.add_mem hn (hcy ▸ h))
      obtain ⟨t, ht⟩ := hsimp _ hyr
      have hm' : c * op y ∈ M' := by
        have := M'.sub_mem hzM' (hNM' hn)
        rwa [add_sub_cancel_left] at this
      rw [Ideal.span_le, Set.singleton_subset_iff]
      have hsplit : op y = op (y - y * c.unop * t) + op t * (c * op y) := by
        apply MulOpposite.unop_injective
        simp only [unop_add, unop_op, unop_mul]
        noncomm_ring
      rw [SetLike.mem_coe, hsplit]
      exact M'.add_mem (hNM' ht) (M'.mul_mem_left _ hm')
  have key : (∀ x ∈ (⊤ : Ideal R), op x ∈ N) ∨ G := by
    refine semiArtinian_induction (fun I => (∀ x ∈ I, op x ∈ N) ∨ G)
      (Or.inl fun x hx => by simp [(Submodule.mem_bot R).mp hx])
      (fun c hne hdir hc => ?_) (fun I hI2 hIC hItop => ?_)
    · by_cases hg : G
      · exact Or.inr hg
      · refine Or.inl fun x hx => ?_
        obtain ⟨J, hJc, hxJ⟩ := (Submodule.mem_sSup_of_directed hne hdir).mp hx
        exact ((hc J hJc).2.resolve_right hg) x hxJ
    rcases hIC with hIN | hg
    swap
    · exact ⟨⊤, lt_top_iff_ne_top.mpr hItop, inferInstance, Or.inr hg⟩
    have _ : I.IsTwoSided := hI2
    set A := R ⧸ I
    set f : R →+* A := Ideal.Quotient.mk I with hf
    have hsurj : Function.Surjective f := Ideal.Quotient.mk_surjective
    have _ : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr hItop
    have hsaA : P_177.left A := p177_quotient I hsa
    have hsemiA : ∀ a : A, (∀ r : A, a * r * a = 0) → a = 0 := by
      intro a ha
      obtain ⟨a, rfl⟩ := hsurj a
      refine (Ideal.Quotient.eq_zero_iff_mem).mpr (hsp I hI2 a fun r => ?_)
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      simpa [map_mul] using ha (f r)
    have hf0 : ∀ x : R, f x = 0 → op x ∈ N := fun x hx =>
      hIN x ((Ideal.Quotient.eq_zero_iff_mem).mp hx)
    refine ⟨Ideal.comap f (Ring.socle A), ?_, inferInstance, ?_⟩
    · refine lt_of_le_of_ne (fun x hx => ?_) fun hcon =>
        socle_ne_bot_of_semiArtinian hsaA ?_
      · have hx0 : f x = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hx
        rw [Ideal.mem_comap, hx0]
        exact (Ring.socle A).zero_mem
      · rw [← Ideal.map_comap_of_surjective f hsurj (Ring.socle A), ← hcon, hf,
          Ideal.map_quotient_self]
    by_cases hK : ∀ x ∈ Ideal.comap f (Ring.socle A), op x ∈ N
    · exact Or.inl hK
    right
    push Not at hK
    obtain ⟨x, hxK, hxN⟩ := hK
    have hQ : ∀ a ∈ Ring.socle A, ∀ x : R, f x = a → op x ∉ N → G := by
      intro a ha
      rw [socle_eq_sSup_atoms, sSup_eq_iSup'] at ha
      refine Submodule.iSup_induction (motive := fun a => ∀ x : R, f x = a → op x ∉ N → G) _ ha
        (fun p a hap => ?_) ?_ ?_
      · obtain ⟨e, he, -, hpe⟩ := exists_isIdempotentElem_of_isAtom hsemiA p.property
        have hatom : IsAtom (Ideal.span ({e} : Set A)) := hpe ▸ p.property
        obtain ⟨b, rfl⟩ := mem_span_singleton_iff.mp (hpe ▸ hap)
        intro x hfx hxN
        refine hcover x hxN fun r hr => ?_
        have hne : b * e * f r ≠ 0 := by
          intro h
          exact hr (hf0 _ (by rw [map_mul, hfx, h]))
        obtain ⟨t, ht⟩ := exists_eq_mul_of_isAtom hsemiA he hatom b (f r) hne
        obtain ⟨t, rfl⟩ := hsurj t
        refine ⟨t, hf0 _ ?_⟩
        rw [map_sub, map_mul, map_mul, hfx, ← ht, sub_self]
      · intro x hfx hxN
        exact absurd (hf0 x hfx) hxN
      · intro a b ha hb x hfx hxN
        obtain ⟨u, hu⟩ := hsurj a
        by_cases huN : op u ∈ N
        · refine hb (x - u) (by rw [map_sub, hfx, hu, add_sub_cancel_left]) fun h => hxN ?_
          have := N.add_mem h huN
          rwa [← op_add, sub_add_cancel] at this
        · exact ha u hu huN
    exact hQ _ hxK x rfl hxN
  rcases key with h | h
  · exact absurd (by
      rw [Ideal.eq_top_iff_one]
      simpa using h 1 Submodule.mem_top) hN
  · exact h

end PIVRing

end DartLean
