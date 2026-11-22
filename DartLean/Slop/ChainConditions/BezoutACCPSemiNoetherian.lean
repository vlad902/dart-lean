module

public import DartLean.Slop.ChainConditions.Goldie
public import Mathlib.RingTheory.PrincipalIdealDomain
public import DartLean.Slop.RingProperties.P_176.Def

@[expose] public section

/-! # Left Bezout rings with ACC on principal right ideals: maximal submodules

The engine of `T_101265`: a **semiprime, left Goldie, left Bezout ring with ACC on principal right
ideals is left semi-Noetherian** (every nonzero left ideal has a maximal submodule).

## Lattice preliminaries

`NoMaxSub N` says the submodule `N` has no maximal submodule (`∀ C, ¬ C ⋖ N`).  In a modular
lattice:

* `inf_covBy_of_covBy`: if `C ⋖ S`, `K ≤ S` and `K ≰ C` then `K ⊓ C ⋖ K`;
* `noMaxSub_sSup`: a supremum of submodules without maximal submodules has none;
* `NoMaxSub.le_of_covBy_top`: such a submodule lies in every maximal submodule;
* `NoMaxSub.map`: images under linear maps keep the property.

`exists_max_right` turns `WellFoundedGT` on principal left ideals of `Rᵐᵒᵖ` (ACC on principal
right ideals of `R`) into a maximal-element principle for right divisibility.

## The argument (`exists_covBy_of_bezout_accp`)

Let `I` be the largest left ideal with no maximal submodule; it is two-sided (`I r` is an image of
`I`).  Suppose `I ≠ 0`.  Let `E = l(I)`.  Semiprimeness gives `I ∩ E = 0`, `I E = 0`, and
`r(I) ⊆ E`; so `I ⊕ E` is an essential left ideal and contains a regular `x = c₀ + e₀`
(Goldie, `Goldie.exists_mem_nonZeroDivisors_of_isEssential`).  Then `l(c₀) ⊆ E` and
`r(c₀) ⊆ E`.

*Regularity modulo `E`.*  If `r a ∈ E → r ∈ E` for all `r`, then `a z ∈ E → z ∈ E`: the element
`c₀ a + e₀` has zero left annihilator in `R`, hence is regular (Lam (11.14)(a)), and it kills
`z i` for every `i ∈ I`.  This replaces the passage to the quotient ring `R / E` in the informal
proof: no ring structure on `R / E` is needed, only the left module `Q = R / E`.

*Atom.*  By ACC on principal right ideals choose `p` with `c₀ ∈ pR`, `Rp + E ≠ R`, and `pR`
maximal among such.  Then `p` is left regular modulo `E`, hence right regular modulo `E`, and left
Bezout makes `R p̄` a maximal submodule of `Q` (`Rp + Ry = Rd`, `p = a d`; either `Ra + E = R`,
which puts `y` in `Rp + E`, or `aR = pR` by maximality, `a = p t`, `p (1 - t d) = 0`,
`1 - t d ∈ E`, and `Rp + Ry + E = R`).

*Peeling.*  Let `𝓙` be the largest submodule of `Q` with no maximal submodule (it contains the
image of `I`, hence `c̄₀`).  `𝓙 ≤ R p̄`, and right multiplication by `p` is an injective
endomorphism of `Q` whose range contains `𝓙`, so `𝓙' = {q | q p ∈ 𝓙} ≅ 𝓙` has no maximal
submodule and `𝓙' ≤ 𝓙`.  Choose `c` with `c̄ ∈ 𝓙`, `c₀ ∈ cR + E`, and `c₀ c R` maximal.  Writing
`c ≡ c₁ p` with `c̄₁ ∈ 𝓙`, maximality gives `c₀ c₁ = c₀ c t`, hence `c (1 - t p) ∈ E`, hence
`1 - t p ∈ E` (regularity modulo `E` of `c`), i.e. `Rp + E = R`: a contradiction.
-/

namespace DartLean.BezoutACCP

universe u

section Lattice

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]

/-- `N` has no maximal submodule. -/
def NoMaxSub (N : Submodule R M) : Prop := ∀ C : Submodule R M, ¬ C ⋖ N

/-- Modular-lattice step: if `C ⋖ S`, `K ≤ S` and `K ≰ C`, then `K ⊓ C ⋖ K`. -/
theorem inf_covBy_of_covBy {C S K : Submodule R M} (hC : C ⋖ S) (hK : K ≤ S) (hKC : ¬ K ≤ C) :
    K ⊓ C ⋖ K := by
  have hsup : C ⊔ K = S := by
    rcases hC.eq_or_eq le_sup_left (sup_le hC.le hK) with h | h
    · exact absurd (le_sup_right.trans h.le) hKC
    · exact h
  have h' : C ⋖ C ⊔ K := hsup ▸ hC
  rw [inf_comm]
  exact inf_covBy_of_covBy_sup_left h'

/-- A submodule with no maximal submodule lies in every maximal submodule. -/
theorem NoMaxSub.le_of_covBy_top {K C : Submodule R M} (hK : NoMaxSub K) (hC : C ⋖ ⊤) :
    K ≤ C := by
  by_contra h
  exact hK _ (inf_covBy_of_covBy hC le_top h)

/-- A supremum of submodules without maximal submodules has no maximal submodule. -/
theorem noMaxSub_sSup {S : Set (Submodule R M)} (hS : ∀ K ∈ S, NoMaxSub K) :
    NoMaxSub (sSup S) := by
  intro C hC
  have : ¬ ∀ K ∈ S, K ≤ C := fun h => hC.lt.not_ge (sSup_le h)
  push Not at this
  obtain ⟨K, hKS, hKC⟩ := this
  exact hS K hKS _ (inf_covBy_of_covBy hC (le_sSup hKS) hKC)

/-- The image of a submodule without maximal submodules has no maximal submodule. -/
theorem NoMaxSub.map {N : Type*} [AddCommGroup N] [Module R N] {K : Submodule R M}
    (hK : NoMaxSub K) (f : M →ₗ[R] N) : NoMaxSub (K.map f) := by
  intro C hC
  set D := K ⊓ C.comap f with hD
  have hmapD : D.map f = C := by
    apply le_antisymm
    · exact (Submodule.map_mono inf_le_right).trans (Submodule.map_comap_le f C)
    · intro c hc
      obtain ⟨k, hk, rfl⟩ := hC.le hc
      exact ⟨k, ⟨hk, hc⟩, rfl⟩
  refine hK D ⟨lt_of_le_of_ne inf_le_left fun h => hC.ne ?_, fun X hDX hXK => ?_⟩
  · rw [← hmapD, h]
  · have h1 : C ≤ X.map f := hmapD ▸ Submodule.map_mono hDX.le
    have h2 : X.map f ≤ K.map f := Submodule.map_mono hXK.le
    rcases hC.eq_or_eq h1 h2 with h | h
    · apply hDX.not_ge
      intro x hx
      refine ⟨hXK.le hx, ?_⟩
      change f x ∈ C
      rw [← h]
      exact ⟨x, hx, rfl⟩
    · apply hXK.not_ge
      intro k hk
      have hfk : f k ∈ X.map f := by rw [h]; exact ⟨k, hk, rfl⟩
      obtain ⟨x, hx, hfx⟩ := hfk
      have hkx : k - x ∈ D := by
        refine ⟨K.sub_mem hk (hXK.le hx), ?_⟩
        change f (k - x) ∈ C
        rw [map_sub, hfx, sub_self]
        exact C.zero_mem
      have := X.add_mem (hDX.le hkx) hx
      simpa using this

/-- A nonzero cyclic module `R ⧸ E` has a maximal submodule. -/
theorem exists_covBy_top_quotient {E : Submodule R R} (hE : E ≠ ⊤) :
    ∃ C : Submodule R (R ⧸ E), C ⋖ ⊤ := by
  obtain ⟨M0, hM0, hEM⟩ := Ideal.exists_le_maximal E hE
  refine ⟨Submodule.map E.mkQ M0, ?_⟩
  rw [covBy_top_iff]
  refine ⟨fun h => hM0.ne_top ?_, fun B hB => ?_⟩
  · have h1 : E.mkQ 1 ∈ Submodule.map E.mkQ M0 := by rw [h]; exact Submodule.mem_top
    obtain ⟨m, hm, hm1⟩ := h1
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hm1
    rw [Ideal.eq_top_iff_one]
    have := M0.sub_mem hm (hEM hm1)
    simpa using this
  · have hcomap : M0 < B.comap E.mkQ := by
      refine lt_of_le_of_ne (fun m hm => hB.le ⟨m, hm, rfl⟩) fun h => hB.ne ?_
      rw [h, Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective E)]
    have htop := hM0.out.2 _ hcomap
    rw [← Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective E) B, htop,
      Submodule.map_top, Submodule.range_mkQ]

/-- `P_176.left` (left semi-Noetherian) in covering form. -/
theorem P_176_left_of_forall_covBy {R : Type u} [Ring R]
    (h : ∀ N : Ideal R, N ≠ ⊥ → ∃ C, C ⋖ N) : P_176.left R := by
  intro N hN
  obtain ⟨M, hM⟩ := h N hN
  refine ⟨M, hM.le, hM.ne, fun M' h1 h2 => ?_⟩
  rcases eq_or_ne M' M with h | h
  · exact Or.inl h
  · exact Or.inr (by_contra fun h' => hM.2 (lt_of_le_of_ne h1 (Ne.symm h))
      (lt_of_le_of_ne h2 h'))

end Lattice

section RightPrincipal

variable {R : Type*} [Ring R]

/-- The principal right ideal `yR`, as a principal left ideal of `Rᵐᵒᵖ`. -/
def rprin (y : R) : {I : Ideal Rᵐᵒᵖ // I.IsPrincipal} :=
  ⟨Ideal.span {MulOpposite.op y}, ⟨⟨_, rfl⟩⟩⟩

theorem op_mem_rprin {y z : R} : MulOpposite.op z ∈ (rprin y).val ↔ ∃ r, z = y * r := by
  simp only [rprin, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, ha⟩
    have := congrArg MulOpposite.unop ha
    simp only [MulOpposite.unop_mul, MulOpposite.unop_op] at this
    exact ⟨a.unop, this.symm⟩
  · rintro ⟨r, rfl⟩
    exact ⟨MulOpposite.op r, by rw [MulOpposite.op_mul]⟩

/-- **Maximal elements for right divisibility.**  Under ACC on principal right ideals, every
predicate `P` with a witness has a witness `p` such that `pR` is maximal: any `y` satisfying `P`
with `p ∈ yR` has `y ∈ pR`. -/
theorem exists_max_right (hacc : WellFoundedGT {I : Ideal Rᵐᵒᵖ // I.IsPrincipal})
    (P : R → Prop) {y₀ : R} (h₀ : P y₀) :
    ∃ p, P p ∧ ∀ y, P y → (∃ r, p = y * r) → ∃ r, y = p * r := by
  obtain ⟨m, ⟨p, hp, rfl⟩, hmin⟩ :=
    WellFounded.has_min hacc {I | ∃ y, P y ∧ rprin y = I} ⟨_, y₀, h₀, rfl⟩
  refine ⟨p, hp, fun y hy hpy => ?_⟩
  have hle : rprin p ≤ rprin y := by
    change Ideal.span _ ≤ Ideal.span _
    rw [Ideal.span_singleton_le_iff_mem]
    exact op_mem_rprin.2 hpy
  have hnlt : ¬ rprin p < rprin y := hmin _ ⟨y, hy, rfl⟩
  have heq : rprin y = rprin p := (eq_of_le_of_not_lt hle hnlt).symm
  have hmem : MulOpposite.op y ∈ (rprin p).val := by
    rw [← heq]; exact Ideal.subset_span rfl
  exact op_mem_rprin.1 hmem

end RightPrincipal

section Main

variable {R : Type u} [Ring R]

/-- **Semiprime ∧ left Goldie ∧ left Bezout ∧ ACC on principal right ideals ⟹ every nonzero left
ideal has a maximal submodule.**  The hypotheses are used through: elementwise semiprimeness,
left nonsingularity, finite left uniform dimension.  See the module docstring for the proof. -/
theorem exists_covBy_of_bezout_accp
    (hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0) (hns : IsLeftNonsingular R)
    (hdim : HasFiniteUniformDimension R R) [IsBezout R]
    (hacc : WellFoundedGT {I : Ideal Rᵐᵒᵖ // I.IsPrincipal}) (N : Ideal R) (hN : N ≠ ⊥) :
    ∃ C, C ⋖ N := by
  by_contra hcon
  push Not at hcon
  have hNmax : NoMaxSub N := hcon
  /- Step 1: the largest left ideal `I` with no maximal submodule; it is two-sided. -/
  set I : Ideal R := sSup {K : Ideal R | NoMaxSub K} with hIdef
  have hImax : NoMaxSub I := noMaxSub_sSup fun K hK => hK
  have hNI : N ≤ I := le_sSup hNmax
  have hIr : ∀ i ∈ I, ∀ r : R, i * r ∈ I := fun i hi r =>
    (le_sSup (show _ ∈ {K : Ideal R | NoMaxSub K} from hImax.map (LinearMap.mulRight R r)))
      ⟨i, hi, rfl⟩
  /- Step 2: `E = l(I)` and its interaction with `I` (semiprimeness). -/
  set E : Ideal R := leftAnnihilator (I : Set R) with hEdef
  have hEI : ∀ e ∈ E, ∀ i ∈ I, e * i = 0 := fun e he i hi => he i hi
  have hIE : ∀ i ∈ I, ∀ e ∈ E, i * e = 0 := by
    intro i hi e he
    apply hsemi
    intro r
    have : e * (r * i) = 0 := he _ (I.smul_mem r hi)
    rw [show i * e * r * (i * e) = i * (e * (r * i)) * e by simp only [mul_assoc], this,
      mul_zero, zero_mul]
  have hEr : ∀ e ∈ E, ∀ r : R, e * r ∈ E := fun e he r i hi => by
    rw [mul_assoc]; exact he _ (I.smul_mem r hi)
  have hIinfE : ∀ x ∈ I, x ∈ E → x = 0 := fun x hxI hxE =>
    hsemi x fun r => by rw [mul_assoc]; exact hxE _ (I.smul_mem r hxI)
  have hannr : ∀ z : R, (∀ i ∈ I, i * z = 0) → z ∈ E := by
    intro z hz i hi
    apply hsemi
    intro r
    have : i * r * z = 0 := hz _ (hIr i hi r)
    rw [show z * i * r * (z * i) = z * (i * r * z) * i by simp only [mul_assoc], this,
      mul_zero, zero_mul]
  /- Step 3: `I ⊕ E` is essential, so it contains a regular element `c₀ + e₀`. -/
  have hess : IsEssential (I ⊔ E) := by
    intro L hL hLE
    apply hL
    rw [eq_bot_iff]
    intro l hl
    have h1 : ∀ i ∈ I, i * l = 0 := by
      intro i hi
      have hmem : i * l ∈ (I ⊔ E) ⊓ L :=
        ⟨Submodule.mem_sup_left (hIr i hi l), L.smul_mem i hl⟩
      rw [hLE] at hmem
      exact (Submodule.mem_bot R).mp hmem
    have hmem : l ∈ (I ⊔ E) ⊓ L := ⟨Submodule.mem_sup_right (hannr l h1), hl⟩
    rw [hLE] at hmem
    exact hmem
  obtain ⟨x, hxmem, hxreg⟩ := Goldie.exists_mem_nonZeroDivisors_of_isEssential hsemi hns hdim hess
  obtain ⟨c0, hc0I, e0, he0E, rfl⟩ := Submodule.mem_sup.mp hxmem
  obtain ⟨hxr, hxl⟩ := mem_nonZeroDivisors_iff.mp hxreg
  /- Step 4: `l(c₀) ⊆ E`, `r(c₀) ⊆ E`, `c₀ E = 0`. -/
  have hc0l : ∀ r, r * c0 = 0 → r ∈ E := by
    intro r hr
    apply hannr
    intro i hi
    apply hxl
    have h1 : i * r * c0 = 0 := by rw [mul_assoc, hr, mul_zero]
    have h2 : i * r * e0 = 0 := hIE _ (hIr i hi r) e0 he0E
    rw [mul_add, h1, h2, add_zero]
  have hc0r : ∀ z, c0 * z = 0 → z ∈ E := by
    intro z hz i hi
    apply hxr
    have h2 : e0 * (z * i) = 0 := hEI e0 he0E _ (I.smul_mem z hi)
    rw [add_mul, h2, ← mul_assoc, hz, zero_mul, add_zero]
  have hc0E : ∀ e ∈ E, c0 * e = 0 := hIE c0 hc0I
  have hc0lE : ∀ r, r * c0 ∈ E → r ∈ E := fun r hr =>
    hc0l r (hIinfE _ (I.smul_mem r hc0I) hr)
  /- Step 5: left regular modulo `E` implies right regular modulo `E`. -/
  have hS2E : ∀ a : R, (∀ r, r * a ∈ E → r ∈ E) → ∀ z, a * z ∈ E → z ∈ E := by
    intro a ha z hz
    have hreg : c0 * a + e0 ∈ nonZeroDivisors R := by
      refine Goldie.mem_nonZeroDivisors_of_leftAnnihilator_eq_bot hdim hns fun r hr => ?_
      have hIpart : r * c0 * a ∈ I := hIr _ (I.smul_mem r hc0I) a
      have hEpart : r * e0 ∈ E := E.smul_mem r he0E
      have hsum : r * c0 * a + r * e0 = 0 := by rw [mul_assoc, ← mul_add]; exact hr
      have h1 : r * c0 * a = 0 := hIinfE _ hIpart (by
        rw [eq_neg_of_add_eq_zero_left hsum]; exact E.neg_mem hEpart)
      have hrE : r ∈ E := hc0lE r (ha _ (by rw [h1]; exact E.zero_mem))
      have h2 : r * e0 = 0 := by rw [h1, zero_add] at hsum; exact hsum
      apply hxl
      rw [mul_add, hEI r hrE c0 hc0I, h2, add_zero]
    intro i hi
    apply (mem_nonZeroDivisors_iff.mp hreg).1
    have h1 : a * z * i = 0 := hz i hi
    have h2 : e0 * (z * i) = 0 := hEI e0 he0E _ (I.smul_mem z hi)
    calc (c0 * a + e0) * (z * i) = c0 * (a * z * i) + e0 * (z * i) := by
          simp only [add_mul, mul_assoc]
      _ = 0 := by rw [h1, h2, mul_zero, add_zero]
  /- Step 6: the module `Q = R ⧸ E` and its largest submodule `𝓙` with no maximal submodule. -/
  have hEtop : E ≠ ⊤ := by
    intro h
    apply hN
    rw [eq_bot_iff]
    intro n hn
    have h1 : (1 : R) ∈ E := by rw [h]; exact Submodule.mem_top
    have := h1 n (hNI hn)
    rw [one_mul] at this
    exact (Submodule.mem_bot R).mpr this
  have hmk : ∀ r s : R, (Submodule.Quotient.mk r : R ⧸ E) = Submodule.Quotient.mk s ↔
      r - s ∈ E := fun r s => Submodule.Quotient.eq E
  have hsmul : ∀ r s : R, r • (Submodule.Quotient.mk s : R ⧸ E) =
      Submodule.Quotient.mk (r * s) := fun r s => rfl
  set J : Submodule R (R ⧸ E) := sSup {K | NoMaxSub K} with hJdef
  have hJmax : NoMaxSub J := noMaxSub_sSup fun K hK => hK
  have hc0J : (Submodule.Quotient.mk c0 : R ⧸ E) ∈ J :=
    (le_sSup (show _ ∈ {K : Submodule R (R ⧸ E) | NoMaxSub K} from hImax.map E.mkQ))
      ⟨c0, hc0I, rfl⟩
  have hJtop : J ≠ ⊤ := by
    obtain ⟨C, hC⟩ := exists_covBy_top_quotient hEtop
    intro h
    exact hJmax C (by rw [h]; exact hC)
  have hspan_top : ∀ B : Submodule R (R ⧸ E), (Submodule.Quotient.mk 1 : R ⧸ E) ∈ B → B = ⊤ := by
    intro B hB
    rw [eq_top_iff]
    intro q _
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective E q
    have := B.smul_mem r hB
    rwa [hsmul, mul_one] at this
  /- Step 7: the atom `p`. -/
  obtain ⟨p, ⟨⟨s, hs⟩, hpM⟩, hpmax⟩ := exists_max_right hacc
    (fun y => (∃ s, c0 = y * s) ∧ (R ∙ (Submodule.Quotient.mk y : R ⧸ E)) ≠ ⊤) (y₀ := c0)
    ⟨⟨1, (mul_one c0).symm⟩, fun h => hJtop (top_le_iff.mp
      (h.symm.le.trans ((Submodule.span_singleton_le_iff_mem _ _).mpr hc0J)))⟩
  have hpl : ∀ r, r * p ∈ E → r ∈ E := fun r hr =>
    hc0lE r (by rw [hs, ← mul_assoc]; exact hEr _ hr s)
  have hpr := hS2E p hpl
  have hMcov : (R ∙ (Submodule.Quotient.mk p : R ⧸ E)) ⋖ ⊤ := by
    rw [covBy_top_iff]
    refine ⟨hpM, fun B hB => ?_⟩
    obtain ⟨q, hqB, hqM⟩ := IsConcreteLE.exists_of_lt hB
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective E q
    obtain ⟨d, hd⟩ := (IsBezout.isPrincipal_of_FG (Ideal.span {p, y})
      (Submodule.fg_span (Set.toFinite _))).principal
    have hp' : p ∈ Submodule.span R {d} := by
      rw [← hd]; exact Ideal.subset_span (by simp)
    have hy' : y ∈ Submodule.span R {d} := by
      rw [← hd]; exact Ideal.subset_span (by simp)
    have hd' : d ∈ Ideal.span ({p, y} : Set R) := by
      rw [hd]; exact Submodule.mem_span_singleton_self d
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hp'
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hy'
    obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp hd'
    rw [smul_eq_mul] at ha hb
    by_cases haM : (R ∙ (Submodule.Quotient.mk a : R ⧸ E)) = ⊤
    · exfalso
      apply hqM
      have h1 : (Submodule.Quotient.mk 1 : R ⧸ E) ∈ (R ∙ (Submodule.Quotient.mk a : R ⧸ E)) := by
        rw [haM]; exact Submodule.mem_top
      obtain ⟨w, hw⟩ := Submodule.mem_span_singleton.mp h1
      rw [hsmul, hmk] at hw
      have hdw : (Submodule.Quotient.mk d : R ⧸ E) = w • Submodule.Quotient.mk p := by
        rw [hsmul, hmk, ← ha]
        have h' : d - w * (a * d) = -((w * a - 1) * d) := by noncomm_ring
        rw [h']
        exact E.neg_mem (hEr _ hw d)
      rw [← hb, ← hsmul, hdw]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    · obtain ⟨t, ht⟩ := hpmax a ⟨⟨d * s, by rw [hs, ← ha, mul_assoc]⟩, haM⟩ ⟨d, ha.symm⟩
      have h1 : p * (1 - t * d) ∈ E := by
        have : p * (1 - t * d) = 0 := by
          rw [mul_sub, mul_one, ← mul_assoc, ← ht, ha, sub_self]
        rw [this]; exact E.zero_mem
      have h2 := hpr _ h1
      apply hspan_top
      have h3 : (Submodule.Quotient.mk 1 : R ⧸ E) = t • Submodule.Quotient.mk d := by
        rw [hsmul, hmk]
        exact h2
      rw [h3, ← huv]
      refine B.smul_mem t ?_
      rw [Submodule.Quotient.mk_add, ← hsmul, ← hsmul]
      exact B.add_mem (B.smul_mem _ (hB.le (Submodule.mem_span_singleton_self _)))
        (B.smul_mem _ hqB)
  /- Step 8: peeling.  `𝓙 ≤ R p̄`, and right multiplication by `p` maps `𝓙' = ρ⁻¹ 𝓙 ≤ 𝓙` onto
  `𝓙`. -/
  have hJM : J ≤ R ∙ (Submodule.Quotient.mk p : R ⧸ E) := hJmax.le_of_covBy_top hMcov
  set ρ : (R ⧸ E) →ₗ[R] (R ⧸ E) := E.mapQ E (LinearMap.mulRight R p) (fun e he => hEr e he p)
    with hρdef
  have hρ : ∀ r : R, ρ (Submodule.Quotient.mk r) = Submodule.Quotient.mk (r * p) := fun r => rfl
  have hρinj : Function.Injective ρ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective E q
    rw [LinearMap.mem_ker, hρ, Submodule.Quotient.mk_eq_zero] at hq
    exact (Submodule.mem_bot R).mpr ((Submodule.Quotient.mk_eq_zero E).mpr (hpl r hq))
  have hJrange : J ≤ LinearMap.range ρ := by
    intro q hq
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hJM hq)
    exact ⟨Submodule.Quotient.mk r, by rw [hρ, ← hsmul, hr]⟩
  have hJ'max : NoMaxSub (J.comap ρ) := by
    intro D hD
    have := Submodule.map_covBy_of_injective hρinj hD
    rw [Submodule.map_comap_eq_self hJrange] at this
    exact hJmax _ this
  have hJ'J : J.comap ρ ≤ J :=
    le_sSup (show _ ∈ {K : Submodule R (R ⧸ E) | NoMaxSub K} from hJ'max)
  /- Step 9: a right-maximal `c`, and the contradiction. -/
  obtain ⟨z, ⟨c, rfl, hcJ, s', hs'⟩, hzmax⟩ := exists_max_right hacc
    (fun z => ∃ y, z = c0 * y ∧ (Submodule.Quotient.mk y : R ⧸ E) ∈ J ∧ ∃ s, c0 - y * s ∈ E)
    (y₀ := c0 * c0) ⟨c0, rfl, hc0J, 1, by rw [mul_one, sub_self]; exact E.zero_mem⟩
  obtain ⟨q1, hq1⟩ := hJrange hcJ
  obtain ⟨c1, rfl⟩ := Submodule.Quotient.mk_surjective E q1
  have hc1J : (Submodule.Quotient.mk c1 : R ⧸ E) ∈ J := hJ'J (show ρ _ ∈ J by rw [hq1]; exact hcJ)
  rw [hρ, hmk] at hq1
  have hcc1 : c - c1 * p ∈ E := by
    have := E.neg_mem hq1
    rwa [neg_sub] at this
  have hc1P : c0 - c1 * (p * s') ∈ E := by
    have : c0 - c1 * (p * s') = (c0 - c * s') + (c - c1 * p) * s' := by noncomm_ring
    rw [this]
    exact E.add_mem hs' (hEr _ hcc1 s')
  have hzle : c0 * c = c0 * c1 * p := by
    have : c0 * c - c0 * c1 * p = c0 * (c - c1 * p) := by noncomm_ring
    rw [← sub_eq_zero, this, hc0E _ hcc1]
  obtain ⟨t, ht⟩ := hzmax _ ⟨c1, rfl, hc1J, p * s', hc1P⟩ ⟨p, hzle⟩
  have hc1t : c1 - c * t ∈ E := hc0r _ (by rw [mul_sub, ht, mul_assoc, sub_self])
  have hctp : c * (1 - t * p) ∈ E := by
    have : c * (1 - t * p) = (c - c1 * p) + (c1 - c * t) * p := by noncomm_ring
    rw [this]
    exact E.add_mem hcc1 (hEr _ hc1t p)
  have hcl : ∀ r, r * c ∈ E → r ∈ E := fun r hr => hc0lE r (by
    have : r * c0 = r * (c0 - c * s') + r * c * s' := by noncomm_ring
    rw [this]
    exact E.add_mem (E.smul_mem r hs') (hEr _ hr s'))
  have h1tp := hS2E c hcl _ hctp
  apply hpM
  apply hspan_top
  have : (Submodule.Quotient.mk 1 : R ⧸ E) = t • Submodule.Quotient.mk p := by
    rw [hsmul, hmk]; exact h1tp
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

end Main

end DartLean.BezoutACCP
