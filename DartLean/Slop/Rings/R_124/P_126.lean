module

public import DartLean.Slop.RingProperties.P_126.Def
public import DartLean.Slop.Rings.R_124.Def
public import DartLean.Slop.Divisibility.SubringCover
public import Mathlib.Data.Rat.Floor
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

namespace DartLean

/-! # `RING_000124` (Cohn's `F₂[Γ]`) **is** a Schreier domain (`PROP_000126`)

`Γ = {(0,0)} ∪ ℚ_{>0}²` and `R_124 = F₂[Γ]`.  DART records `PROP_000126 = true` for this ring,
following P. M. Cohn, *Bezout rings and their subrings*, Math. Proc. Camb. Phil. Soc. **64**
(1968) 251–264 (the example after Theorem 2.4).

The proof below does **not** go through Cohn's monoid-theoretic criterion.  Instead we observe
that `Γ` is a **directed union of free rank-two submonoids** (`exists_emb`), so `F₂[Γ]` is a
directed union of copies of the polynomial ring `F₂[X, Y]`; `DartLean.SubringCover` then turns
"UFD" into the two halves of Cohn's Schreier condition — every element primal, and integrally
closed.  Note the union itself is very far from a UFD: `R_124` is not even a GCD domain
(`Rings/R_124/P_123.lean`).

The same argument would fail for the *closed* quadrant `ℚ²_{≥0}`, whose boundary points
`(a, 0)`, `(0, b)` never sit in a common free rank-two cone with an interior point. -/

namespace R_124.Core

open AddMonoidAlgebra

/-! ### A free rank-two submonoid through any finite subset of `Γ` -/


/-- The additive monoid map `ℕ² → Γ` determined by two generators of `Γ`. -/
def emb (g₁ g₂ : CohnMonoid) : (Fin 2 →₀ ℕ) →+ CohnMonoid where
  toFun f := f 0 • g₁ + f 1 • g₂
  map_zero' := by simp
  map_add' a b := by simp only [Finsupp.add_apply, add_smul]; abel

theorem emb_apply (g₁ g₂ : CohnMonoid) (f : Fin 2 →₀ ℕ) :
    emb g₁ g₂ f = f 0 • g₁ + f 1 • g₂ := rfl

/-- Multiplying a rational by a multiple of its denominator produces an integer. -/
theorem exists_intCast_mul {q : ℚ} {n : ℕ} (h : q.den ∣ n) : ∃ z : ℤ, (n : ℚ) * q = z := by
  obtain ⟨c, rfl⟩ := h
  have hd : ((q.den : ℚ)) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have key : (q.num : ℚ) = q * (q.den : ℚ) := (div_eq_iff hd).mp (Rat.num_div_den q)
  refine ⟨c * q.num, ?_⟩
  push_cast
  linear_combination (-(c : ℚ)) * key

/-- **The key geometric fact.**  Every finite subset of `Γ = {0} ∪ ℚ²_{>0}` lies inside a *free*
rank-two submonoid `ℕg₁ + ℕg₂ ⊆ Γ`.

Clear denominators with `D`, take `N` bigger than every numerator, and put
`g₁ = (N, 1)/(D(N²−1))`, `g₂ = (1, N)/(D(N²−1))`.  If `D·x = (a, b)` then
`x = (aN − b)·g₁ + (bN − a)·g₂`, and both coefficients are non-negative integers because
`a, b ≤ N` while `a, b ≥ 1` unless `x = 0`. -/
theorem exists_emb (F : Finset CohnMonoid) :
    ∃ g₁ g₂ : CohnMonoid, Function.Injective (emb g₁ g₂) ∧
      ∀ x ∈ F, ∃ f, emb g₁ g₂ f = x := by
  classical
  set D : ℕ := ∏ x ∈ F, ((x : ℚ × ℚ).1.den * (x : ℚ × ℚ).2.den) with hDdef
  have hD : 0 < D :=
    Finset.prod_pos fun x _ ↦ Nat.mul_pos (x : ℚ × ℚ).1.den_pos (x : ℚ × ℚ).2.den_pos
  have hDQ : (0:ℚ) < (D:ℚ) := by exact_mod_cast hD
  have hint : ∀ x ∈ F, (∃ a : ℤ, (D:ℚ) * (x:ℚ × ℚ).1 = a) ∧ (∃ b : ℤ, (D:ℚ) * (x:ℚ × ℚ).2 = b) := by
    intro x hx
    exact ⟨exists_intCast_mul ((dvd_mul_right _ _).trans (Finset.dvd_prod_of_mem _ hx)),
      exists_intCast_mul ((dvd_mul_left _ _).trans (Finset.dvd_prod_of_mem _ hx))⟩
  set N : ℕ := 2 + ∑ x ∈ F, (⌈(D:ℚ) * (x:ℚ × ℚ).1⌉₊ + ⌈(D:ℚ) * (x:ℚ × ℚ).2⌉₊) with hNdef
  have hN2 : 2 ≤ N := Nat.le_add_right _ _
  have hNQ : (2:ℚ) ≤ (N:ℚ) := by exact_mod_cast hN2
  have hbd : ∀ x ∈ F, (D:ℚ) * (x:ℚ × ℚ).1 ≤ (N:ℚ) ∧ (D:ℚ) * (x:ℚ × ℚ).2 ≤ (N:ℚ) := by
    intro x hx
    have hsum : (⌈(D:ℚ) * (x:ℚ × ℚ).1⌉₊ + ⌈(D:ℚ) * (x:ℚ × ℚ).2⌉₊) ≤
        ∑ y ∈ F, (⌈(D:ℚ) * (y:ℚ × ℚ).1⌉₊ + ⌈(D:ℚ) * (y:ℚ × ℚ).2⌉₊) :=
      Finset.single_le_sum (f := fun y : CohnMonoid ↦ ⌈(D:ℚ) * (y:ℚ × ℚ).1⌉₊ + ⌈(D:ℚ) * (y:ℚ × ℚ).2⌉₊)
        (fun _ _ ↦ Nat.zero_le _) hx
    have h1 : ⌈(D:ℚ) * (x:ℚ × ℚ).1⌉₊ ≤ N := by omega
    have h2 : ⌈(D:ℚ) * (x:ℚ × ℚ).2⌉₊ ≤ N := by omega
    constructor
    · exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    · exact (Nat.le_ceil _).trans (by exact_mod_cast h2)
  set c : ℚ := (D:ℚ) * ((N:ℚ)^2 - 1) with hcdef
  have hNsq : (0:ℚ) < (N:ℚ)^2 - 1 := by nlinarith
  have hc : (0:ℚ) < c := mul_pos hDQ hNsq
  have hcne : c ≠ 0 := ne_of_gt hc
  have hg1 : ((N:ℚ)/c, 1/c) ∈ CohnMonoid := Or.inr ⟨div_pos (by linarith) hc, div_pos one_pos hc⟩
  have hg2 : ((1:ℚ)/c, (N:ℚ)/c) ∈ CohnMonoid := Or.inr ⟨div_pos one_pos hc, div_pos (by linarith) hc⟩
  refine ⟨⟨_, hg1⟩, ⟨_, hg2⟩, ?_, ?_⟩
  · intro u v huv
    have h := congrArg Subtype.val huv
    simp only [emb_apply] at h
    push_cast at h
    rw [Prod.ext_iff] at h
    obtain ⟨h1, h2⟩ := h
    simp only [Prod.fst_add, Prod.snd_add, nsmul_eq_mul, Prod.fst_mul, Prod.snd_mul,
      Prod.fst_natCast, Prod.snd_natCast] at h1 h2
    have e1 : (u 0 : ℚ) * (N:ℚ) + (u 1 : ℚ) = (v 0 : ℚ) * (N:ℚ) + (v 1 : ℚ) := by
      field_simp at h1; linarith
    have e2 : (u 0 : ℚ) + (u 1 : ℚ) * (N:ℚ) = (v 0 : ℚ) + (v 1 : ℚ) * (N:ℚ) := by
      field_simp at h2; linarith
    have key : ((u 0 : ℚ) - (v 0 : ℚ)) * ((N:ℚ)^2 - 1) = 0 := by
      linear_combination (N:ℚ) * e1 - e2
    have hu0 : (u 0 : ℚ) = (v 0 : ℚ) := by
      rcases mul_eq_zero.mp key with hk | hk
      · linarith
      · linarith
    have hu1 : (u 1 : ℚ) = (v 1 : ℚ) := by linear_combination e1 - (N:ℚ) * hu0
    ext i
    fin_cases i
    · exact_mod_cast hu0
    · exact_mod_cast hu1
  · intro x hx
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hint x hx
    obtain ⟨hbd1, hbd2⟩ := hbd x hx
    have haN : a ≤ (N:ℤ) := by rw [ha] at hbd1; exact_mod_cast hbd1
    have hbN : b ≤ (N:ℤ) := by rw [hb] at hbd2; exact_mod_cast hbd2
    have hcase : (a = 0 ∧ b = 0) ∨ (1 ≤ a ∧ 1 ≤ b) := by
      rcases mem_CohnMonoid.mp x.property with ⟨p1, p2⟩ | ⟨p1, p2⟩
      · refine Or.inl ⟨?_, ?_⟩
        · have : ((a:ℚ)) = 0 := by rw [← ha, p1, mul_zero]
          exact_mod_cast this
        · have : ((b:ℚ)) = 0 := by rw [← hb, p2, mul_zero]
          exact_mod_cast this
      · refine Or.inr ⟨?_, ?_⟩
        · have h' : (0:ℚ) < (a:ℚ) := by rw [← ha]; exact mul_pos hDQ p1
          have : (0:ℤ) < a := by exact_mod_cast h'
          omega
        · have h' : (0:ℚ) < (b:ℚ) := by rw [← hb]; exact mul_pos hDQ p2
          have : (0:ℤ) < b := by exact_mod_cast h'
          omega
    have hNz : (0:ℤ) ≤ (N:ℤ) := Int.natCast_nonneg N
    have hα0 : 0 ≤ a * (N:ℤ) - b := by
      rcases hcase with ⟨p1, p2⟩ | ⟨p1, p2⟩
      · simp [p1, p2]
      · nlinarith
    have hβ0 : 0 ≤ b * (N:ℤ) - a := by
      rcases hcase with ⟨p1, p2⟩ | ⟨p1, p2⟩
      · simp [p1, p2]
      · nlinarith
    have hαQ : (((a * (N:ℤ) - b).toNat : ℕ) : ℚ) = (a:ℚ) * (N:ℚ) - (b:ℚ) := by
      have h' : (((a * (N:ℤ) - b).toNat : ℕ) : ℤ) = a * (N:ℤ) - b := Int.toNat_of_nonneg hα0
      exact_mod_cast congrArg (fun z : ℤ ↦ (z:ℚ)) h'
    have hβQ : (((b * (N:ℤ) - a).toNat : ℕ) : ℚ) = (b:ℚ) * (N:ℚ) - (a:ℚ) := by
      have h' : (((b * (N:ℤ) - a).toNat : ℕ) : ℤ) = b * (N:ℤ) - a := Int.toNat_of_nonneg hβ0
      exact_mod_cast congrArg (fun z : ℤ ↦ (z:ℚ)) h'
    refine ⟨Finsupp.equivFunOnFinite.symm ![(a * (N:ℤ) - b).toNat, (b * (N:ℤ) - a).toNat], ?_⟩
    apply Subtype.ext
    rw [emb_apply]
    push_cast
    rw [Prod.ext_iff]
    simp only [Finsupp.coe_equivFunOnFinite_symm, Matrix.cons_val_zero, Matrix.cons_val_one,
      Prod.fst_add, Prod.snd_add, nsmul_eq_mul, Prod.fst_mul, Prod.snd_mul,
      Prod.fst_natCast, Prod.snd_natCast, hαQ, hβQ]
    have hDne : ((D:ℚ)) ≠ 0 := ne_of_gt hDQ
    have hNsqne : ((N:ℚ)^2 - 1) ≠ 0 := ne_of_gt hNsq
    rw [hcdef]
    constructor
    · field_simp
      linear_combination (-((N:ℚ)^2 - 1)) * ha
    · field_simp
      linear_combination (-((N:ℚ)^2 - 1)) * hb

/-! ### From free submonoids of `Γ` to polynomial subrings of `F₂[Γ]` -/

/-- The ring map `F₂[X, Y] → F₂[Γ]` induced by a pair of generators of `Γ`. -/
noncomputable def phi (g₁ g₂ : CohnMonoid) : MvPolynomial (Fin 2) (ZMod 2) →+* R_124 :=
  AddMonoidAlgebra.mapDomainRingHom (ZMod 2) (emb g₁ g₂)

theorem phi_injective {g₁ g₂ : CohnMonoid} (he : Function.Injective (emb g₁ g₂)) :
    Function.Injective (phi g₁ g₂) :=
  AddMonoidAlgebra.mapDomain_injective he

/-- An element of `F₂[Γ]` all of whose exponents are `ℕ`-combinations of `g₁, g₂` comes from
`F₂[X, Y]`. -/
theorem mem_range_phi {g₁ g₂ : CohnMonoid} (he : Function.Injective (emb g₁ g₂)) (y : R_124)
    (hy : ∀ m ∈ y.coeff.support, m ∈ Set.range (emb g₁ g₂)) :
    y ∈ Set.range (phi g₁ g₂) := by
  have hcoeff : y.coeff ∈ Set.range (Finsupp.mapDomain (emb g₁ g₂)) := by
    rw [Finsupp.mem_range_mapDomain_iff _ he]
    intro m hm
    by_contra hc
    exact hm (hy m (Finsupp.mem_support_iff.mpr hc))
  obtain ⟨z, hz⟩ := hcoeff
  refine ⟨(AddMonoidAlgebra.ofCoeff z : MvPolynomial (Fin 2) (ZMod 2)), ?_⟩
  apply AddMonoidAlgebra.coeff_injective
  simpa [phi, AddMonoidAlgebra.mapDomainRingHom, AddMonoidAlgebra.mapDomain] using hz

/-- The subring of `F₂[Γ]` cut out by a free rank-two submonoid is a copy of `F₂[X, Y]`, hence
both a decomposition monoid and integrally closed. -/
theorem exists_subring (s : Finset R_124) :
    ∃ S : Subring R_124, (DecompositionMonoid S ∧ IsIntegrallyClosed S) ∧ ∀ y ∈ s, y ∈ S := by
  classical
  obtain ⟨g₁, g₂, he, hF⟩ := exists_emb (s.biUnion fun y ↦ y.coeff.support)
  refine ⟨(phi g₁ g₂).range, ⟨?_, ?_⟩, ?_⟩
  · exact SubringCover.decompositionMonoid_of_ringEquiv
      (RingEquiv.ofBijective (phi g₁ g₂).rangeRestrict
        ⟨fun p q h ↦ phi_injective he (congrArg Subtype.val h),
          (phi g₁ g₂).rangeRestrict_surjective⟩)
  · exact IsIntegrallyClosed.of_equiv
      (RingEquiv.ofBijective (phi g₁ g₂).rangeRestrict
        ⟨fun p q h ↦ phi_injective he (congrArg Subtype.val h),
          (phi g₁ g₂).rangeRestrict_surjective⟩)
  · intro y hy
    exact mem_range_phi he y fun m hm ↦ hF m (Finset.mem_biUnion.mpr ⟨y, hy, hm⟩)

/-! ### The two halves of the Schreier condition -/

/-- Every element of `F₂[Γ]` is primal. -/
theorem decompositionMonoid_R_124 : DecompositionMonoid R_124 :=
  SubringCover.decompositionMonoid_of_cover fun a b c d ↦ by
    classical
    obtain ⟨S, ⟨hd, -⟩, hmem⟩ := exists_subring {a, b, c, d}
    exact ⟨S, hd, hmem a (by simp), hmem b (by simp), hmem c (by simp), hmem d (by simp)⟩

/-- `F₂[Γ]` is integrally closed. -/
theorem isIntegrallyClosed_R_124 : IsIntegrallyClosed R_124 :=
  SubringCover.isIntegrallyClosed_of_cover fun s ↦ by
    obtain ⟨S, ⟨-, hi⟩, hmem⟩ := exists_subring s
    exact ⟨S, hi, hmem⟩

end R_124.Core

/-- **`RING_000124` is a Schreier domain** — DART's `PROP_000126 = true`, Cohn's example. -/
@[dart_ring_property]
theorem P_126_R_124 : P_126 R_124 := by
  refine ⟨inferInstance, ⟨inferInstance, inferInstance, R_124.Core.isIntegrallyClosed_R_124⟩, ?_⟩
  intro a b c h
  obtain ⟨a₁, a₂, h₁, h₂, h₃⟩ := R_124.Core.decompositionMonoid_R_124.primal a h
  exact ⟨a₁, a₂, h₃, h₁, h₂⟩

end DartLean
