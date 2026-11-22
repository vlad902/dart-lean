module

public import DartLean.RingProperties.P_112.Def
public import DartLean.Slop.RingProperties.P_124.Def
public import DartLean.Slop.RingProperties.P_166.Def
public import DartLean.Slop.RingProperties.P_176.Def
public import DartLean.Slop.Valuation.Prufer

@[expose] public section

universe u

namespace DartLean

/-! # `T_100940` — Prüfer ∧ atomic ∧ h-local ⟹ semi-Noetherian

**Proof.**  Let `R` be a Prüfer domain that is atomic and h-local, and `N ≠ 0` an ideal.

1. If `N ⊄ 𝔪` for a maximal ideal `𝔪`, then `N ∩ 𝔪` is a maximal submodule of `N`
   (`N / (N ∩ 𝔪) ≅ R / 𝔪`; `maximal_inf_of_not_le`).
2. Otherwise `N` lies in every maximal ideal; since `N ≠ 0` lies in only finitely many (h-local,
   finiteness half), `R` has finitely many maximal ideals.
3. A Prüfer domain with finitely many maximal ideals is Bézout (`isBezout_of_finite_maximal`).
   For `x ≠ 0`, the splitting of `R² ↠ (x, y)` gives `a + d = 1`, `a y = c x`, `b y = d x`
   (`exists_dualBasis_pair`).  Choose `α` with `α ∈ 𝔪` for the maximal `𝔪 ⊇ {a, b}` and
   `1 - α ∈ 𝔪` for the others (they are comaximal finite intersections).  Then for
   `z = α x + (1 - α) y`, `u = α a + (1 - α) c`, `v = α b + (1 - α) d` one has `z a = u x`,
   `z b = v x`, `z c = u y`, `z d = v y`, and `(u, v) = R` because at each `𝔪` either `a` or
   `b` (case `α ≡ 1`) or `d = 1 - a` (case `α ≡ 0`) survives.  With `p u + q v = 1`,
   `x = z (p a + q b)` and `y = z (p c + q d)`, so `(x, y) = (z)`.  (This is the classical "an
   invertible ideal of a semilocal domain is principal".)
4. An atomic Bézout domain is a UFD (irreducibles are prime in a GCD domain), hence Noetherian
   (`IsBezout.TFAE`), and a nonzero ideal of a Noetherian ring has a maximal submodule.

Only the finiteness half of h-local is used.  Prüfer cannot be dropped: an atomic local domain
with `𝔪 = 𝔪² ≠ 0` is h-local but `𝔪` has no maximal submodule.

This project's own argument: DaRT's publications were searched and no source states this rule,
so `citation: []`.  `R` is commutative, so the side of semi-Noetherian is immaterial; the mirror
is `T_100940_right`. -/

namespace PruferAtomicSemiNoetherian

variable {R : Type u} [CommRing R]

/-- The maximal-submodule condition of `P_176`, for one ideal. -/
def HasMaxSub (N : Ideal R) : Prop :=
  ∃ M : Ideal R, M ≤ N ∧ M ≠ N ∧ ∀ M' : Ideal R, M ≤ M' → M' ≤ N → M' = M ∨ M' = N

/-- **Step 1.** If `N ⊄ 𝔪` for a maximal `𝔪`, then `N ⊓ 𝔪` is a maximal submodule of `N`. -/
theorem maximal_inf_of_not_le {N m : Ideal R} (hm : m.IsMaximal) (hNm : ¬ N ≤ m) :
    HasMaxSub N := by
  refine ⟨N ⊓ m, inf_le_left, fun h => hNm (h ▸ inf_le_right), fun M' hM1 hM2 => ?_⟩
  by_cases hM'm : M' ≤ m
  · exact Or.inl (le_antisymm (le_inf hM2 hM'm) hM1)
  · right
    refine le_antisymm hM2 fun n hn => ?_
    obtain ⟨x, hxM', hxm⟩ := Set.not_subset.mp hM'm
    obtain ⟨y, i, hi, hyi⟩ := hm.exists_inv hxm
    have hni : n * i ∈ M' := hM1 ⟨N.mul_mem_right _ hn, m.mul_mem_left _ hi⟩
    have : n = (n * y) * x + n * i := by rw [mul_assoc, ← mul_add, hyi, mul_one]
    rw [this]
    exact M'.add_mem (M'.mul_mem_left _ hxM') hni

/-- **Step 4 (last part).** In a Noetherian ring every nonzero ideal has a maximal submodule. -/
theorem hasMaxSub_of_isNoetherianRing [IsNoetherianRing R] {N : Ideal R} (hN : N ≠ ⊥) :
    HasMaxSub N := by
  obtain ⟨M, ⟨hMN, hMne⟩, hmax⟩ := (wellFounded_gt (α := Ideal R)).has_min
    {M : Ideal R | M ≤ N ∧ M ≠ N} ⟨⊥, bot_le, hN.symm⟩
  refine ⟨M, hMN, hMne, fun M' hM1 hM2 => ?_⟩
  by_cases h : M' = N
  · exact Or.inr h
  · exact Or.inl (eq_of_le_of_not_lt hM1 (hmax M' ⟨hM2, h⟩)).symm

variable [IsDomain R]

/-- **Step 3.** A Prüfer domain with finitely many maximal ideals is Bézout. -/
theorem isBezout_of_finite_maximal (h : ∀ I : Ideal R, I.FG → Module.Projective R I)
    (hf : {m : Ideal R | m.IsMaximal}.Finite) : IsBezout R := by
  classical
  refine IsBezout.iff_span_pair_isPrincipal.mpr fun x y => ?_
  by_cases hx : x = 0
  · subst hx
    exact ⟨⟨y, by rw [Ideal.span_insert, Ideal.span_singleton_eq_bot.mpr rfl, bot_sup_eq]⟩⟩
  obtain ⟨a, b, c, d, had, hay, hby⟩ := exists_dualBasis_pair h x y hx
  -- the two classes of maximal ideals
  set S₀ : Finset (Ideal R) := hf.toFinset.filter fun m => a ∈ m ∧ b ∈ m
  set S₁ : Finset (Ideal R) := hf.toFinset.filter fun m => ¬ (a ∈ m ∧ b ∈ m)
  have hcop : S₀.inf id ⊔ S₁.inf id = ⊤ := by
    by_contra hne
    obtain ⟨n, hn, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨m₀, hm₀, hm₀n⟩ := (hn.isPrime.inf_le' (s := S₀) (f := id)).mp (le_sup_left.trans hle)
    obtain ⟨m₁, hm₁, hm₁n⟩ := (hn.isPrime.inf_le' (s := S₁) (f := id)).mp (le_sup_right.trans hle)
    simp only [S₀, S₁, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hm₀ hm₁
    have e₀ : m₀ = n := hm₀.1.eq_of_le hn.ne_top hm₀n
    have e₁ : m₁ = n := hm₁.1.eq_of_le hn.ne_top hm₁n
    exact hm₁.2 (e₁ ▸ e₀ ▸ hm₀.2)
  obtain ⟨α, hα, β, hβ, hαβ⟩ := Submodule.mem_sup.mp (hcop.symm ▸ Submodule.mem_top : (1 : R) ∈ _)
  have hα' : ∀ m ∈ S₀, α ∈ m := fun m hm => (Finset.inf_le hm : S₀.inf id ≤ m) hα
  have hβ' : ∀ m ∈ S₁, 1 - α ∈ m := fun m hm => by
    rw [← hαβ, add_sub_cancel_left]; exact (Finset.inf_le hm : S₁.inf id ≤ m) hβ
  set z := α * x + (1 - α) * y
  set u := α * a + (1 - α) * c
  set v := α * b + (1 - α) * d
  have huv : Ideal.span {u, v} = ⊤ := by
    by_contra hne
    obtain ⟨n, hn, hle⟩ := Ideal.exists_le_maximal _ hne
    have hun : u ∈ n := hle (Ideal.subset_span (by simp))
    have hvn : v ∈ n := hle (Ideal.subset_span (by simp))
    have hnS : n ∈ hf.toFinset := hf.mem_toFinset.mpr hn
    by_cases hab : a ∈ n ∧ b ∈ n
    · have hαn : α ∈ n := hα' n (Finset.mem_filter.mpr ⟨hnS, hab⟩)
      -- `v ≡ d = 1 - a ≢ 0`
      have hd : d ∈ n := by
        have : d = v - α * b + α * d := by simp only [v]; ring
        rw [this]
        exact n.add_mem (n.sub_mem hvn (n.mul_mem_right _ hαn)) (n.mul_mem_right _ hαn)
      have : (1 : R) ∈ n := by rw [← had]; exact n.add_mem hab.1 hd
      exact hn.ne_top ((Ideal.eq_top_iff_one _).mpr this)
    · have h1α : 1 - α ∈ n := hβ' n (Finset.mem_filter.mpr ⟨hnS, hab⟩)
      apply hab
      constructor
      · have : a = u - (1 - α) * c + (1 - α) * a := by simp only [u]; ring
        rw [this]
        exact n.add_mem (n.sub_mem hun (n.mul_mem_right _ h1α)) (n.mul_mem_right _ h1α)
      · have : b = v - (1 - α) * d + (1 - α) * b := by simp only [v]; ring
        rw [this]
        exact n.add_mem (n.sub_mem hvn (n.mul_mem_right _ h1α)) (n.mul_mem_right _ h1α)
  obtain ⟨p, q, hpq⟩ := Ideal.mem_span_pair.mp (huv ▸ Submodule.mem_top : (1 : R) ∈ _)
  have hx' : (p * a + q * b) * z = x := by
    have e1 : z * a = u * x := by simp only [z, u]; linear_combination (1 - α) * hay
    have e2 : z * b = v * x := by simp only [z, v]; linear_combination (1 - α) * hby
    linear_combination p * e1 + q * e2 + x * hpq
  have hy' : (p * c + q * d) * z = y := by
    have e1 : z * c = u * y := by simp only [z, u]; linear_combination (-α) * hay
    have e2 : z * d = v * y := by simp only [z, v]; linear_combination (-α) * hby
    linear_combination p * e1 + q * e2 + y * hpq
  refine ⟨⟨z, le_antisymm ?_ ?_⟩⟩
  · rw [Ideal.span_le]
    rintro w (rfl | rfl)
    · exact Ideal.mem_span_singleton'.mpr ⟨_, hx'⟩
    · exact Ideal.mem_span_singleton'.mpr ⟨_, hy'⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    exact Ideal.mem_span_pair.mpr ⟨α, 1 - α, rfl⟩

/-- **Step 4.** An atomic Bézout domain is Noetherian (a UFD, hence a PID). -/
theorem isNoetherianRing_of_isBezout [IsBezout R]
    (hat : ∀ a : R, a ≠ 0 → ¬IsUnit a → ∃ f : List R, (∀ b ∈ f, Irreducible b) ∧ f.prod = a) :
    IsNoetherianRing R := by
  have hufm : UniqueFactorizationMonoid R := by
    refine UniqueFactorizationMonoid.of_exists_prime_factors fun a ha => ?_
    by_cases hu : IsUnit a
    · exact ⟨0, by simp, by simpa using (associated_one_iff_isUnit.mpr hu).symm⟩
    · obtain ⟨f, hirr, hprod⟩ := hat a ha hu
      refine ⟨(f : Multiset R), fun b hb => (hirr b hb).prime, ?_⟩
      rw [Multiset.prod_coe, hprod]; exact Associated.refl a
  exact ((IsBezout.tfae (R := R)).out 3 1).mp hufm

/-- **Core of T_100940.** A Prüfer domain that is atomic and in which every nonzero ideal lies in
finitely many maximal ideals is semi-Noetherian. -/
theorem hasMaxSub (h : ∀ I : Ideal R, I.FG → Module.Projective R I)
    (hat : ∀ a : R, a ≠ 0 → ¬IsUnit a → ∃ f : List R, (∀ b ∈ f, Irreducible b) ∧ f.prod = a)
    (hfin : ∀ I : Ideal R, I ≠ ⊥ → {m : Ideal R | m.IsMaximal ∧ I ≤ m}.Finite)
    {N : Ideal R} (hN : N ≠ ⊥) : HasMaxSub N := by
  by_cases hex : ∃ m : Ideal R, m.IsMaximal ∧ ¬ N ≤ m
  · obtain ⟨m, hm, hNm⟩ := hex
    exact maximal_inf_of_not_le hm hNm
  push Not at hex
  have hf : {m : Ideal R | m.IsMaximal}.Finite :=
    (hfin N hN).subset fun m hm => ⟨hm, hex m hm⟩
  have := isBezout_of_finite_maximal h hf
  have := isNoetherianRing_of_isBezout hat
  exact hasMaxSub_of_isNoetherianRing hN

end PruferAtomicSemiNoetherian

variable {R : Type u} [Ring R]

/-- **T_100940** (matching `T_100940/LOG.yaml`, side codes `0:112 ∧ 0:124 ∧ 0:166 ⟹ 2:176`):
*Prüfer ∧ atomic ∧ h-local ⟹ semi-Noetherian.* -/
@[dart_ring_theorem]
theorem T_100940 : P_112 R ∧ P_124 R ∧ P_166 R → P_176.left R := by
  rintro ⟨⟨hc, hdom, hpr⟩, ⟨_, _, hat⟩, ⟨_, _, hhl⟩⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsDomain R := hdom
  exact fun N hN => PruferAtomicSemiNoetherian.hasMaxSub hpr hat hhl.finite_maximal hN

/-- **T_100940, mirror** (side codes `0:112 ∧ 0:124 ∧ 0:166 ⟹ 3:176`). -/
theorem T_100940_right : P_112 R ∧ P_124 R ∧ P_166 R → P_176.right R := by
  rintro ⟨h112, h124, h166⟩
  exact T_100940 (R := Rᵐᵒᵖ) ⟨P_112.symmetric h112, P_124.symmetric h124, P_166.symmetric h166⟩

end DartLean
