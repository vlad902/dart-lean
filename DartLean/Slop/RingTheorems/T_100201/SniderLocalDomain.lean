module

public import DartLean.Slop.Dimension.LocalFiniteGlobalDimension
public import DartLean.Slop.Dimension.KrullDeviation
public import DartLean.Slop.Divisibility.PIRJohnson

@[expose] public section

universe u

open CategoryTheory

namespace DartLean

/-! # Snider's theorem: a Noetherian local ring of global dimension `≤ 3` is a domain

R. L. Snider, *Noncommutative regular local rings of dimension 3*, Proc. Amer. Math. Soc. **104**
(1988), 49–50 (Faith, *Rings and Things*, Thm 14.23).  Left-handed here: `S` left and right
Noetherian, local (`S ⧸ J` a division ring), **left** global dimension `≤ 3`
(`isDomain_of_globalDimension_le_three`); the right global dimension is then finite too by
Auslander's theorem (`globalDimension_op_le_globalDimension`).

## Proof (Snider's, with two repairs)

Let `N` be the prime radical (largest nilpotent ideal, `exists_largest_nilpotent`).
1. Walker / Chatters–Hajarnavis 10.6 (`NilRank.isDomain_mod_of_globalDimension_le`) applied to `S`
   and to `Sᵐᵒᵖ` (the latter needs the finite *right* global dimension): `S ⧸ N` is a domain and
   `N` is `C(N)`-torsion on **both** sides.
2. Let `x₁, …, xₙ` be a minimal generating family of the left ideal `N`.  Multiplying successively
   (Snider's "common `y`" step glosses an Ore argument; `x₁ c₁ = 0`, `(x₂ c₁) c₂ = 0`, … suffices,
   `exists_mul_eq_zero_right`) there are `y, c ∉ N` with `N y = 0` and `c xⱼ = 0` for all `j`.
3. `l(y) = N`, so `S ⧸ N ≅ S y` and `pd (S ⧸ S y) ≤ 3` give `pd N ≤ 1`: the kernel `M` of
   `f : Sⁿ → N` is projective, hence free, `M ≅ Sᵐ` (`exists_linearEquiv_pi_of_projective`), and
   `M ⊆ Jⁿ` by minimality (`not_isUnit_of_relation`).
4. `n ≤ m` (`le_of_kernel_free`): `c eⱼ ∈ M`, and reducing the resulting matrix identity modulo
   `N` gives an injective `(S⧸N)ⁿ → (S⧸N)ᵐ`; `S ⧸ N` is a Noetherian domain, so it has the strong
   rank condition.  (Snider instead computes `m = n` with reduced rank; only `n ≤ m` is needed.)
5. Krull dimension (`snider_kdim`): with `α` the least deviation of a nonzero left ideal and `T`
   the largest left ideal of deviation `≤ α` (two-sided), an injective `φ : Sⁿ → Sⁿ` with image in
   `M` (via `n ≤ m`) and `KLE.small_of_injective` force `Σ T xᵢ = 0`, i.e. `Tⁿ ⊆ M`; reading off a
   coordinate, `T = T J`, and Nakayama on the right (right Noetherian) gives `T = 0`, absurd.
   Hence `n = 0`, `N = 0`, and `S` is a domain. -/

section Op

variable {S : Type u} [Ring S]

/-- The left ideal of `Sᵐᵒᵖ` (= right ideal of `S`) underlying a two-sided ideal `I` of `S`. -/
def opTwoSidedIdeal (I : Ideal S) [I.IsTwoSided] : Ideal Sᵐᵒᵖ where
  carrier := {x | x.unop ∈ I}
  add_mem' := fun ha hb ↦ I.add_mem ha hb
  zero_mem' := I.zero_mem
  smul_mem' := fun r x hx ↦ by
    change x.unop * r.unop ∈ I
    exact I.mul_mem_right _ hx

theorem mem_opTwoSidedIdeal {I : Ideal S} [I.IsTwoSided] {x : Sᵐᵒᵖ} : x ∈ opTwoSidedIdeal I ↔ x.unop ∈ I :=
  Iff.rfl

instance (I : Ideal S) [I.IsTwoSided] : (opTwoSidedIdeal I).IsTwoSided :=
  ⟨fun b ha ↦ by
    change b.unop * _ ∈ I
    exact I.mul_mem_left _ ha⟩

theorem unop_mem_pow_of_mem_pow_opTwoSidedIdeal (I : Ideal S) [I.IsTwoSided] :
    ∀ j : ℕ, ∀ x ∈ (opTwoSidedIdeal I) ^ (j + 1), x.unop ∈ I ^ (j + 1) := by
  intro j
  induction j with
  | zero => intro x hx; rw [Submodule.pow_one] at hx ⊢; exact hx
  | succ j ih =>
    intro x hx
    rw [Submodule.pow_succ] at hx
    refine Submodule.mul_induction_on (C := fun x ↦ x.unop ∈ I ^ (j + 1 + 1)) hx
      (fun a ha b hb ↦ ?_) (fun a b ha hb ↦ ?_)
    · change b.unop * a.unop ∈ I ^ (j + 1 + 1)
      rw [Submodule.pow_succ' (M := I) (n := j + 1) (by omega)]
      exact Submodule.mul_mem_mul hb (ih a ha)
    · rw [MulOpposite.unop_add]; exact Submodule.add_mem _ ha hb

theorem opTwoSidedIdeal_pow_eq_bot (I : Ideal S) [I.IsTwoSided] {K : ℕ} (hK : I ^ (K + 1) = ⊥) :
    (opTwoSidedIdeal I) ^ (K + 1) = ⊥ :=
  eq_bot_iff.mpr fun x hx ↦ by
    have := unop_mem_pow_of_mem_pow_opTwoSidedIdeal I K x hx
    rw [hK, Submodule.mem_bot] at this
    exact (Submodule.mem_bot _).mpr (MulOpposite.unop_injective this)

end Op

section Successive

variable {S : Type u} [Ring S] {N : Ideal S} [N.IsTwoSided]

omit [N.IsTwoSided] in
/-- **A common left annihilator outside `N`** (successive multiplication). -/
theorem exists_mul_eq_zero_left (hdom : ∀ a b : S, a * b ∈ N → a ∈ N ∨ b ∈ N)
    (htors : ∀ x ∈ N, ∃ c, c ∉ N ∧ c * x = 0) {ι : Type*} (s : Finset ι) (x : ι → S)
    (hx : ∀ j, x j ∈ N) : ∃ c, c ∉ N ∧ ∀ j ∈ s, c * x j = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, fun h ↦ ?_, by simp⟩
    obtain ⟨c, hc, hc0⟩ := htors 0 N.zero_mem
    exact hc (by simpa using N.mul_mem_left c h)
  | insert a s _ ih =>
    obtain ⟨c, hc, hcs⟩ := ih
    obtain ⟨d, hd, hdc⟩ := htors (c * x a) (N.mul_mem_left c (hx a))
    refine ⟨d * c, fun h ↦ (hdom d c h).elim hd hc, fun j hj ↦ ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [mul_assoc, hdc]
    · rw [mul_assoc, hcs j hj, mul_zero]

/-- **A common right annihilator outside `N`** (successive multiplication). -/
theorem exists_mul_eq_zero_right (hdom : ∀ a b : S, a * b ∈ N → a ∈ N ∨ b ∈ N)
    (htors : ∀ x ∈ N, ∃ c, c ∉ N ∧ x * c = 0) {ι : Type*} (s : Finset ι) (x : ι → S)
    (hx : ∀ j, x j ∈ N) : ∃ c, c ∉ N ∧ ∀ j ∈ s, x j * c = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, fun h ↦ ?_, by simp⟩
    obtain ⟨c, hc, hc0⟩ := htors 0 N.zero_mem
    exact hc (by simpa using N.mul_mem_right c h)
  | insert a s _ ih =>
    obtain ⟨c, hc, hcs⟩ := ih
    obtain ⟨d, hd, hdc⟩ := htors (x a * c) (N.mul_mem_right c (hx a))
    refine ⟨c * d, fun h ↦ (hdom c d h).elim hc hd, fun j hj ↦ ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [← mul_assoc, hdc]
    · rw [← mul_assoc, hcs j hj, zero_mul]

end Successive

/-! ## The rank inequality `n ≤ m` -/

section Rank

variable {S : Type u} [Ring S] {N : Ideal S} [N.IsTwoSided]

/-- **`n ≤ m`**: if `ψ : Sᵐ → Sⁿ` has every `c eⱼ` (`c ∉ N`) in its image and `S ⧸ N` is a
left Noetherian domain, then `n ≤ m` (strong rank condition for `S ⧸ N`). -/
theorem le_of_kernel_free [IsNoetherianRing S] (hdom : ∀ a b : S, a * b ∈ N → a ∈ N ∨ b ∈ N)
    (h1N : (1 : S) ∉ N) {n m : ℕ} (ψ : (Fin m → S) →ₗ[S] (Fin n → S)) (c : S) (hc : c ∉ N)
    (hcM : ∀ j : Fin n, ∃ w : Fin m → S, ψ w = c • Pi.single j 1) : n ≤ m := by
  classical
  choose w hw using hcM
  have : IsNoetherianRing (S ⧸ N) := NilRank.isNoetherianRing_quotient' (N := N)
  have : Nontrivial (S ⧸ N) := ⟨⟨Ideal.Quotient.mk N 1, 0, fun h ↦
    h1N (Ideal.Quotient.eq_zero_iff_mem.mp h)⟩⟩
  have hnzd : ∀ a b : S ⧸ N, a * b = 0 → a = 0 ∨ b = 0 := by
    intro a b hab
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hab
    rcases hdom a b hab with h | h
    · exact Or.inl (Ideal.Quotient.eq_zero_iff_mem.mpr h)
    · exact Or.inr (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  set mk := Ideal.Quotient.mk N
  let red : ∀ {k : ℕ}, (Fin k → S) → (Fin k → S ⧸ N) := fun v i ↦ mk (v i)
  let Φ : (Fin n → S ⧸ N) →ₗ[S ⧸ N] (Fin m → S ⧸ N) :=
    Fintype.linearCombination (S ⧸ N) fun j ↦ red (w j)
  let ψb : (Fin m → S ⧸ N) →ₗ[S ⧸ N] (Fin n → S ⧸ N) :=
    Fintype.linearCombination (S ⧸ N) fun k ↦ red (ψ (Pi.single k 1))
  have hred : ∀ v : Fin m → S, ψb (red v) = red (ψ v) := by
    intro v
    conv_rhs => rw [show v = ∑ k, v k • (Pi.single k (1 : S) : Fin m → S) by
      ext j; simp [Pi.single_apply]]
    ext i
    simp [ψb, red, Fintype.linearCombination_apply, Finset.sum_apply, map_sum, mk]
  have hΦ : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker] at hu
    have h0 : ψb (Φ u) = 0 := by rw [hu, map_zero]
    have hcomp : ∀ i, ψb (Φ u) i = u i * mk c := by
      intro i
      simp only [Φ, Fintype.linearCombination_apply, map_sum, map_smul, hred, hw]
      simp [red, Finset.sum_apply, Pi.single_apply, mk, apply_ite (Ideal.Quotient.mk N)]
    refine (Submodule.mem_bot _).mpr (funext fun i ↦ ?_)
    have := hcomp i
    rw [h0] at this
    rcases hnzd _ _ this.symm with h | h
    · exact h
    · exact absurd (Ideal.Quotient.eq_zero_iff_mem.mp h) hc
  exact le_of_fin_injective (S ⧸ N) Φ hΦ

end Rank

/-! ## The Krull-dimension argument -/

section Kdim

open KrullDev

variable {S : Type u} [Ring S]

/-- `Tⁿ` is the largest submodule of `Sⁿ` of deviation `≤ α` when `T` is the largest left ideal
of deviation `≤ α`. -/
theorem le_pi_of_KLE [IsNoetherianRing S] {α : Ordinal.{u}} {T : Submodule S S}
    (hTmax : ∀ X : Submodule S S, KLE α ⊥ X → X ≤ T) {k : ℕ} {X : Submodule S (Fin k → S)}
    (hX : KLE α ⊥ X) : X ≤ Submodule.pi Set.univ fun _ ↦ T := by
  intro v hv i _
  exact hTmax _ (hX.map (LinearMap.proj i)) ⟨v, hv, rfl⟩

theorem KLE_pi [IsNoetherianRing S] {α : Ordinal.{u}} {T : Submodule S S} (hT : KLE α ⊥ T)
    (k : ℕ) : KLE α ⊥ (Submodule.pi Set.univ fun _ : Fin k ↦ T) := by
  classical
  have hsup : ∀ s : Finset (Fin k),
      KLE α ⊥ (s.sup fun i ↦ T.map (LinearMap.single S (fun _ : Fin k ↦ S) i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact KLE_of_le le_rfl
    | insert a s _ ih => rw [Finset.sup_insert]; exact (hT.map _).sup ih
  refine (hsup Finset.univ).sub le_rfl fun v hv ↦ ?_
  rw [show v = ∑ i, Pi.single i (v i) from (Finset.univ_sum_single v).symm]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  exact (Finset.le_sup (f := fun i ↦ T.map (LinearMap.single S (fun _ : Fin k ↦ S) i))
    (Finset.mem_univ i)) (Submodule.mem_map.mpr ⟨v i, hv i (Set.mem_univ i), by simp⟩)

/-- **Snider's Krull-dimension argument.**  Over a left and right Noetherian local ring there is
no exact `0 → Sᵐ → Sⁿ → S` with `1 ≤ n ≤ m` whose kernel lies in `Jⁿ`. -/
theorem snider_kdim [IsNoetherianRing S] [IsLocalRing S] (hop : IsNoetherianRing Sᵐᵒᵖ)
    {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m) (f : (Fin n → S) →ₗ[S] S)
    (ψ : (Fin m → S) →ₗ[S] (Fin n → S)) (hψ : Function.Injective ψ)
    (hrange : LinearMap.range ψ = LinearMap.ker f)
    (hJ : ∀ v ∈ LinearMap.ker f, ∀ i, ¬ IsUnit (v i)) : False := by
  classical
  -- the least deviation `α` of a nonzero left ideal
  let 𝒜 : Set Ordinal.{u} := {β | ∃ I : Submodule S S, I ≠ ⊥ ∧ KLE β ⊥ I}
  have hne : 𝒜.Nonempty := by
    obtain ⟨β, hβ⟩ := exists_KLE (⊤ : Submodule S S) ⊥ bot_le
    exact ⟨β, ⊤, top_ne_bot, hβ⟩
  set α := sInf 𝒜
  obtain ⟨I₀, hI₀, hα⟩ := csInf_mem hne
  have hmin : ∀ I : Submodule S S, I ≠ ⊥ → ∀ β < α, ¬ KLE β ⊥ I :=
    fun I hI β hβ h ↦ not_lt.mpr (csInf_le' (show β ∈ 𝒜 from ⟨I, hI, h⟩)) hβ
  obtain ⟨T, hT, hTmax⟩ := exists_largest_KLE (R := S) (V := S) α
  set Tpi : ∀ k : ℕ, Submodule S (Fin k → S) := fun k ↦ Submodule.pi Set.univ fun _ ↦ T
  have hTI₀ : I₀ ≤ T := hTmax I₀ hα
  -- `T` is two-sided
  have hTr : ∀ t ∈ T, ∀ r : S, t * r ∈ T := fun t ht r ↦
    hTmax _ (hT.map (LinearMap.mulRight S r)) ⟨t, ht, rfl⟩
  -- the injective endomorphism `φ = ψ ∘ ι` of `Sⁿ`
  let ι : (Fin n → S) →ₗ[S] (Fin m → S) :=
    LinearMap.pi fun k ↦ if h : (k : ℕ) < n then LinearMap.proj ⟨k, h⟩ else 0
  have hι : Function.Injective ι := by
    intro v v' h
    funext i
    have := congrFun h (Fin.castLE hnm i)
    simpa [ι, i.isLt] using this
  let φ := ψ ∘ₗ ι
  have hφ : Function.Injective φ := hψ.comp hι
  have hφT : (Tpi n).map φ ≤ Tpi n := by
    rw [Submodule.map_comp]
    exact le_pi_of_KLE hTmax (((KLE_pi hT n).map ι).map ψ)
  have hφM : (Tpi n).map φ ≤ LinearMap.ker f := by
    rw [← hrange, Submodule.map_comp]
    exact LinearMap.map_le_range
  -- `A = Σ T xᵢ = f (Tⁿ)` vanishes
  have hA : (Tpi n).map f = ⊥ := by
    by_contra hA
    rcases KLE.small_of_injective φ hφ hφT (KLE_pi hT n) with h | ⟨β, hβ, hk⟩
    · apply hA
      refine eq_bot_iff.mpr ?_
      rintro _ ⟨v, hv, rfl⟩
      exact (Submodule.mem_bot S).mpr (LinearMap.mem_ker.mp (hφM (h hv)))
    · exact hmin _ hA β hβ (KLE.map_of_ker f (hk.sub (le_inf hφT hφM) le_rfl))
  have hTker : Tpi n ≤ LinearMap.ker f := fun v hv ↦ by
    have : f v ∈ (Tpi n).map f := ⟨v, hv, rfl⟩
    rw [hA, Submodule.mem_bot] at this
    exact this
  -- `T` as a left ideal of `Sᵐᵒᵖ`, and `T ≤ J T`
  let i₀ : Fin n := ⟨0, hn⟩
  let T' : Ideal Sᵐᵒᵖ :=
    { carrier := {x | x.unop ∈ T}
      add_mem' := fun ha hb ↦ T.add_mem ha hb
      zero_mem' := T.zero_mem
      smul_mem' := fun r x hx ↦ hTr _ hx r.unop }
  have hT'fg : T'.FG := IsNoetherian.noetherian T'
  have hT'bot : T' = ⊥ := by
    refine Submodule.FG.eq_bot_of_le_jacobson_smul hT'fg fun x hx ↦ ?_
    set t := x.unop
    have hxT : t ∈ T := hx
    have hv : (Pi.single i₀ t : Fin n → S) ∈ Tpi n := by
      intro i _
      by_cases h : i = i₀
      · subst h; simpa using hxT
      · simp [h, T.zero_mem]
    obtain ⟨w, hw⟩ : (Pi.single i₀ t : Fin n → S) ∈ LinearMap.range ψ := hrange ▸ hTker hv
    have hwT : w ∈ Tpi m := by
      have hspan : KLE α ⊥ ((Submodule.span S {w}).map ψ) := by
        rw [Submodule.map_span, Set.image_singleton, hw]
        exact (KLE_pi hT n).sub le_rfl
          ((Submodule.span_le).mpr (Set.singleton_subset_iff.mpr hv))
      exact le_pi_of_KLE hTmax (KLE.of_map_injective ψ hψ hspan)
        (Submodule.mem_span_singleton_self w)
    have ht : t = ∑ k, w k * ψ (Pi.single k 1) i₀ := by
      have := congrFun hw i₀
      rw [show w = ∑ k, w k • (Pi.single k (1 : S) : Fin m → S) by
        ext j; simp [Pi.single_apply]] at this
      simpa [map_sum, Finset.sum_apply] using this.symm
    have hx' : x = ∑ k, MulOpposite.op (ψ (Pi.single k 1) i₀) • MulOpposite.op (w k) := by
      apply MulOpposite.unop_injective
      simp [Finset.unop_sum, ← ht, t]
    rw [hx']
    refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem_smul ?_ (hwT k (Set.mem_univ k))
    refine IsLocalRing.mem_jacobson_of_not_isUnit ?_
    rw [isUnit_op]
    exact hJ _ (hrange ▸ LinearMap.mem_range_self ψ _) i₀
  apply hI₀
  refine eq_bot_iff.mpr fun t ht ↦ ?_
  have : MulOpposite.op t ∈ T' := hTI₀ ht
  rw [hT'bot, Submodule.mem_bot] at this
  exact (Submodule.mem_bot S).mpr (MulOpposite.op_injective this)

end Kdim

/-! ## Snider's theorem -/

/-- **Snider's theorem** (Proc. AMS 104 (1988), 49–50), left-handed: a left and right Noetherian
local ring of left global dimension `≤ 3` is a domain. -/
theorem isDomain_of_globalDimension_le_three (S : Type u) [Ring S] [IsLocalRing S]
    [IsNoetherianRing S] (hop : IsNoetherianRing Sᵐᵒᵖ) (hgl : globalDimension.{u} S ≤ 3) :
    IsDomain S := by
  classical
  obtain ⟨N, hN2, ⟨k, hk⟩, -, hsemi⟩ := PIRJohnson.exists_largest_nilpotent (R := S)
  have : N.IsTwoSided := hN2
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := by
    rcases k with _ | K
    · exfalso
      rw [Submodule.pow_zero, Ideal.one_eq_top] at hk
      exact top_ne_bot hk
    · exact ⟨K, rfl⟩
  -- Walker / Chatters–Hajarnavis on both sides
  obtain ⟨hdom, hltors⟩ := NilRank.isDomain_mod_of_globalDimension_le hgl N hk hsemi
  have hgl' : globalDimension.{u} Sᵐᵒᵖ ≤ 3 :=
    (globalDimension_op_le_globalDimension S).trans hgl
  have hsemi' : ∀ x : Sᵐᵒᵖ, (∀ r, x * r * x ∈ opTwoSidedIdeal N) → x ∈ opTwoSidedIdeal N := fun x h ↦
    hsemi x.unop fun r ↦ by
      have := h (MulOpposite.op r)
      rwa [mem_opTwoSidedIdeal, MulOpposite.unop_mul, MulOpposite.unop_mul, MulOpposite.unop_op,
        ← mul_assoc] at this
  obtain ⟨-, hrtors'⟩ := NilRank.isDomain_mod_of_globalDimension_le (R := Sᵐᵒᵖ) hgl'
    (opTwoSidedIdeal N) (opTwoSidedIdeal_pow_eq_bot N hk) hsemi'
  have hrtors : ∀ x ∈ N, ∃ c, c ∉ N ∧ x * c = 0 := by
    intro x hx
    obtain ⟨c, hc, hcx⟩ := hrtors' (MulOpposite.op x) hx
    exact ⟨c.unop, hc, by simpa using congrArg MulOpposite.unop hcx⟩
  have h1N : (1 : S) ∉ N := fun h ↦ by
    obtain ⟨c, hc, hc0⟩ := hltors 1 h
    exact hc (by rw [mul_one] at hc0; rw [hc0]; exact N.zero_mem)
  -- it suffices that `N = 0`
  suffices hN0 : N = ⊥ by
    have : NoZeroDivisors S := ⟨fun {a b} hab ↦ by
      have := hdom a b (by rw [hab]; exact N.zero_mem)
      simpa [hN0] using this⟩
    exact NoZeroDivisors.to_isDomain S
  by_contra hN0
  -- a minimal generating family of the left ideal `N`
  obtain ⟨n, x, hx⟩ := exists_isMinGen (R := S) (P := N)
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exfalso
      apply hN0
      refine eq_bot_iff.mpr fun z hz ↦ ?_
      have : (⟨z, hz⟩ : N) ∈ (⊥ : Submodule S N) := by
        rw [← Submodule.span_empty, ← Set.range_eq_empty x, hx.1]; exact Submodule.mem_top
      simpa using congrArg Subtype.val ((Submodule.mem_bot S).mp this)
    · exact h
  let xs : Fin n → S := fun j ↦ (x j : S)
  obtain ⟨c, hcN, hc⟩ := exists_mul_eq_zero_left hdom hltors Finset.univ xs fun j ↦ (x j).property
  obtain ⟨y, hyN, hy⟩ := exists_mul_eq_zero_right hdom hrtors Finset.univ xs fun j ↦ (x j).property
  -- `N y = 0` and `l(y) = N`
  have hNy : ∀ z ∈ N, z * y = 0 := by
    have key : ∀ w : N, w ∈ Submodule.span S (Set.range x) → (w : S) * y = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw => obtain ⟨j, rfl⟩ := hw; exact hy j (Finset.mem_univ j)
      | zero => simp
      | add w w' _ _ h h' => simp [add_mul, h, h']
      | smul r w _ h => simp [mul_assoc, h]
    intro z hz
    exact key ⟨z, hz⟩ (hx.1 ▸ Submodule.mem_top)
  let μ : S →ₗ[S] S := LinearMap.mulRight S y
  have hker : LinearMap.ker μ = N := by
    ext r
    simp only [LinearMap.mem_ker, μ, LinearMap.mulRight_apply]
    exact ⟨fun h ↦ (hdom r y (by rw [h]; exact N.zero_mem)).resolve_right hyN, hNy r⟩
  -- projective dimensions: `pd N ≤ 1`
  have hR : ∀ j, HasProjectiveDimensionLT (ModuleCat.of S S) (j + 1) := by
    intro j
    have : CategoryTheory.Projective (ModuleCat.of S S) :=
      (IsProjective.iff_projective (R := S) S).mp inferInstance
    have := projective_iff_hasProjectiveDimensionLT_one.mp this
    exact hasProjectiveDimensionLT_of_ge _ 1 (j + 1) (by omega)
  have h3 : HasProjectiveDimensionLT (ModuleCat.of S (S ⧸ LinearMap.range μ)) (3 + 1) :=
    (globalDimension_le_iff S 3).mp hgl _
  have hrange : HasProjectiveDimensionLT (ModuleCat.of S (LinearMap.range μ)) 3 :=
    (idealShortComplex_shortExact (LinearMap.range μ)).hasProjectiveDimensionLT_X₁ 3 (hR 2) h3
  have hquot : HasProjectiveDimensionLT (ModuleCat.of S (S ⧸ N)) 3 :=
    hasProjectiveDimensionLT_of_iso
      ((Submodule.quotEquivOfEq _ _ hker.symm).trans μ.quotKerEquivRange).toModuleIso.symm 3
  have hNpd : HasProjectiveDimensionLT (ModuleCat.of S N) 2 :=
    (idealShortComplex_shortExact N).hasProjectiveDimensionLT_X₁ 2 (hR 1) hquot
  let f : (Fin n → S) →ₗ[S] N := Fintype.linearCombination S x
  have hf : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]; exact hx.1
  have hM : HasProjectiveDimensionLT (ModuleCat.of S (LinearMap.ker f)) 1 :=
    (kerShortComplex_shortExact f hf).hasProjectiveDimensionLT_X₁ 1
      (hasProjectiveDimensionLT_pi n 0) hNpd
  have : CategoryTheory.Projective (ModuleCat.of S (LinearMap.ker f)) :=
    projective_iff_hasProjectiveDimensionLT_one.mpr hM
  have : Module.Projective S (LinearMap.ker f) :=
    (IsProjective.iff_projective (R := S) _).mpr this
  obtain ⟨m, ⟨e⟩⟩ := exists_linearEquiv_pi_of_projective (R := S) (P := LinearMap.ker f)
  let ψ : (Fin m → S) →ₗ[S] (Fin n → S) := (LinearMap.ker f).subtype ∘ₗ e.symm.toLinearMap
  have hψ : Function.Injective ψ := Subtype.val_injective.comp e.symm.injective
  have hψrange : LinearMap.range ψ = LinearMap.ker f := by
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]
  let f' : (Fin n → S) →ₗ[S] S := N.subtype ∘ₗ f
  have hf' : LinearMap.ker f' = LinearMap.ker f := by
    rw [LinearMap.ker_comp, Submodule.ker_subtype, Submodule.comap_bot]
  have hrel : ∀ v ∈ LinearMap.ker f, ∑ i, v i • x i = 0 := fun v hv ↦ by
    simpa [f, Fintype.linearCombination_apply] using LinearMap.mem_ker.mp hv
  have hJ : ∀ v ∈ LinearMap.ker f', ∀ i, ¬ IsUnit (v i) := fun v hv i ↦
    not_isUnit_of_relation hx v (hrel v (hf' ▸ hv)) i
  have hcM : ∀ j : Fin n, ∃ w : Fin m → S, ψ w = c • Pi.single j 1 := by
    intro j
    have hmem : c • (Pi.single j 1 : Fin n → S) ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker, map_smul]
      apply Subtype.ext
      simpa [f, Fintype.linearCombination_apply, Pi.single_apply] using
        hc j (Finset.mem_univ j)
    rw [← hψrange] at hmem
    exact hmem
  have hnm : n ≤ m := le_of_kernel_free hdom h1N ψ c hcN hcM
  exact snider_kdim hop hn hnm f' ψ hψ (by rw [hψrange, hf']) hJ

end DartLean
