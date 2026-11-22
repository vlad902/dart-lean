module

public import DartLean.Slop.PI.PIRowenCenter

@[expose] public section

/-! # Semiprime PI rings: left Noetherian ⟺ right Noetherian

**Theorem** (`PISemiprimeNoetherian.isNoetherianRing_of_right`; McConnell–Robson, *Noncommutative
Noetherian Rings*, Thm 13.6.15). A semiprime PI ring which is right Noetherian is left Noetherian
(and, applied to `Rᵐᵒᵖ`, conversely).

Route (M–R 13.6.15, with a cheaper prime decomposition and no Goldie quotient ring):

1. **Central coordinates** (`isNoetherianRing_of_central_coords`, M–R 13.6.15 prime case). If `c` is
   a regular element and `c · s = ∑ᵢ φᵢ(s) vᵢ` with every `φᵢ(s)` central, then right Noetherian ⟹
   left Noetherian: a left ideal `L` is recovered from the right submodule of `R^t` spanned by the
   central vectors `(φᵢ(l))ᵢ`, `l ∈ L` (since the entries are central, it is also the left span).
   Such data exist for every nontrivial semiprime PI ring by Formanek's embedding
   (`PIRowen.exists_central_coords`, via Razmyslov's central polynomial and the Cramer identity);
   in a prime ring a nonzero central `c` is regular.
2. **Finitely many primes** (`exists_finset_primes`): with ACC on two-sided ideals every ideal
   contains a product of finitely many primes containing it (Noetherian induction, M–R 2.2.?/
   Lam *First Course* 10.15 style); for semiprime `R` the intersection of these primes is `0`.
3. `R ↪ ∏ R ⧸ Pᵢ` as left `R`-modules, and each `R ⧸ Pᵢ` is a prime PI right Noetherian ring,
   hence left Noetherian by 1.
-/

universe u

namespace DartLean

namespace PISemiprimeNoetherian

open MulOpposite PIRowen

variable {R : Type u} [Ring R]

/-! ### Step 1: central coordinates -/

/-- **Right Noetherian ⟹ left Noetherian, given central coordinates.** If `c` is left regular and
central and `c · s = ∑ᵢ φᵢ(s) vᵢ` with all `φᵢ(s)` central, then a right Noetherian `R` is left
Noetherian (McConnell–Robson 13.6.15, prime case). -/
theorem isNoetherianRing_of_central_coords [IsNoetherianRing Rᵐᵒᵖ] {t : ℕ} {c : R}
    (hreg : ∀ x, c * x = 0 → x = 0) (hcc : c ∈ Subring.center R) (v : Fin t → R)
    (φ : R → Fin t → R) (hφ : ∀ s i, φ s i ∈ Subring.center R)
    (hcs : ∀ s, c * s = ∑ i, φ s i * v i) : IsNoetherianRing R := by
  classical
  let vec : R → Fin t → Rᵐᵒᵖ := fun s i => op (φ s i)
  let Φ : Submodule R R → Submodule Rᵐᵒᵖ (Fin t → Rᵐᵒᵖ) := fun L =>
    Submodule.span Rᵐᵒᵖ (vec '' L)
  have key : ∀ L L' : Submodule R R, Φ L ≤ Φ L' → L ≤ L' := by
    intro L L' hLL' l hl
    have hmem : vec l ∈ Φ L' := hLL' (Submodule.subset_span ⟨l, hl, rfl⟩)
    obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.mp hmem
    choose a ha hag using fun k => (g k).property
    have hcoord : ∀ i, φ l i = ∑ k, φ (a k) i * (f k).unop := by
      intro i
      have := congrArg (fun x => (x i).unop) hfg
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.unop_sum, unop_mul] at this
      change _ = φ l i at this
      rw [← this]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hag k]
      rfl
    have hc : c * l = c * ∑ k, (f k).unop * a k := by
      calc c * l = ∑ i, φ l i * v i := hcs l
        _ = ∑ i, ∑ k, (f k).unop * (φ (a k) i * v i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hcoord i, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← mul_assoc, ← (Subring.mem_center_iff.mp (hφ (a k) i) (f k).unop)]
        _ = ∑ k, (f k).unop * (c * a k) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.mul_sum, hcs]
        _ = c * ∑ k, (f k).unop * a k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← mul_assoc, ← mul_assoc, Subring.mem_center_iff.mp hcc]
    have : l = ∑ k, (f k).unop * a k := by
      have := hreg (l - ∑ k, (f k).unop * a k) (by rw [mul_sub, hc, sub_self])
      exact sub_eq_zero.mp this
    rw [this]
    exact L'.sum_mem fun k _ => L'.smul_mem _ (ha k)
  let emb : Submodule R R ↪o Submodule Rᵐᵒᵖ (Fin t → Rᵐᵒᵖ) :=
    OrderEmbedding.ofMapLEIff Φ fun L L' => ⟨key L L', fun h => Submodule.span_mono
      (Set.image_mono h)⟩
  have : IsNoetherian Rᵐᵒᵖ (Fin t → Rᵐᵒᵖ) := inferInstance
  have hwf : WellFounded (fun x y : Submodule Rᵐᵒᵖ (Fin t → Rᵐᵒᵖ) => x > y) := wellFounded_gt
  exact isNoetherian_mk (emb.dual.wellFounded hwf)

/-- **Prime PI rings**: right Noetherian ⟹ left Noetherian. -/
theorem isNoetherianRing_of_right_of_P_9 [Nontrivial R] [IsNoetherianRing Rᵐᵒᵖ] (hp : P_9 R)
    (hpi : P_51 R) : IsNoetherianRing R := by
  have hsp : P_11 R := fun a ha => (hp a a ha).elim id id
  obtain ⟨t, c, v, φ, hc0, hcc, hφ, hcs⟩ := exists_central_coords hsp hpi
  refine isNoetherianRing_of_central_coords (fun x hx => ?_) hcc v φ hφ hcs
  refine (hp c x fun r => ?_).resolve_left hc0
  rw [← Subring.mem_center_iff.mp hcc r, mul_assoc, hx, mul_zero]

/-! ### Step 2: finitely many primes with zero intersection -/

section Primes

open TwoSidedIdeal

/-- If `a R b ⊆ I` then `(I + (a)) (I + (b)) ⊆ I`, elementwise. -/
theorem mul_mem_of_sup_span {I : TwoSidedIdeal R} {a b : R} (hab : ∀ r, a * r * b ∈ I) {x y : R}
    (hx : x ∈ I ⊔ span {a}) (hy : y ∈ I ⊔ span {b}) : x * y ∈ I := by
  let Y : TwoSidedIdeal R := TwoSidedIdeal.mk' {y | ∀ r, a * r * y ∈ I}
    (fun r => by rw [mul_zero]; exact I.zero_mem)
    (fun hx hy r => by rw [mul_add]; exact I.add_mem (hx r) (hy r))
    (fun hx r => by rw [mul_neg]; exact I.neg_mem (hx r))
    (fun {x y} hy r => by
      have := hy (r * x)
      simpa only [mul_assoc] using this)
    (fun {x y} hx r => by rw [← mul_assoc]; exact I.mul_mem_right _ _ (hx r))
  have hY : ∀ z, z ∈ Y ↔ ∀ r, a * r * z ∈ I := fun z => TwoSidedIdeal.mem_mk' _ _ _ _ _ _ z
  have hBY : I ⊔ span {b} ≤ Y := sup_le (fun z hz => (hY z).mpr fun r => I.mul_mem_left _ _ hz)
    (span_le.mpr (Set.singleton_subset_iff.mpr ((hY b).mpr hab)))
  let X : TwoSidedIdeal R := TwoSidedIdeal.mk' {x | ∀ y ∈ I ⊔ span {b}, x * y ∈ I}
    (fun y _ => by rw [zero_mul]; exact I.zero_mem)
    (fun hx hx' y hy => by rw [add_mul]; exact I.add_mem (hx y hy) (hx' y hy))
    (fun hx y hy => by rw [neg_mul]; exact I.neg_mem (hx y hy))
    (fun {s x} hx y hy => by rw [mul_assoc]; exact I.mul_mem_left _ _ (hx y hy))
    (fun {x s} hx y hy => by
      rw [mul_assoc]; exact hx _ ((I ⊔ span {b}).mul_mem_left _ _ hy))
  have hX : ∀ z, z ∈ X ↔ ∀ y ∈ I ⊔ span {b}, z * y ∈ I :=
    fun z => TwoSidedIdeal.mem_mk' _ _ _ _ _ _ z
  have hAX : I ⊔ span {a} ≤ X := sup_le (fun z hz => (hX z).mpr fun y _ => I.mul_mem_right _ _ hz)
    (span_le.mpr (Set.singleton_subset_iff.mpr ((hX a).mpr fun y hy => by
      simpa using (hY y).mp (hBY hy) 1)))
  exact (hX x).mp (hAX hx) y hy

/-- **Noetherian induction** (McConnell–Robson 2.2.?; Lam, *First Course*, (10.15)–(10.16)): with
ACC on two-sided ideals, every ideal `I` contains a product of `n` elements from the intersection
of finitely many primes containing `I`. -/
theorem exists_finset_primes [WellFoundedGT (TwoSidedIdeal R)] (I : TwoSidedIdeal R) :
    ∃ (F : Finset (TwoSidedIdeal R)) (n : ℕ), (∀ P ∈ F, IsPrimeIdeal P ∧ I ≤ P) ∧
      ∀ x : Fin n → R, (∀ k, ∀ P ∈ F, x k ∈ P) → (List.ofFn x).prod ∈ I := by
  classical
  induction I using WellFoundedGT.induction with
  | _ I ih =>
  by_cases htop : I = ⊤
  · exact ⟨∅, 0, by simp, fun x _ => by rw [htop]; trivial⟩
  by_cases hp : IsPrimeIdeal I
  · exact ⟨{I}, 1, by simp [hp], fun x hx => by simpa using hx 0 I (by simp)⟩
  obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b : R, (∀ r, a * r * b ∈ I) ∧ a ∉ I ∧ b ∉ I := by
    by_contra hcon
    push Not at hcon
    exact hp ⟨htop, fun a b hab => by
      by_contra h
      push Not at h
      exact h.2 (hcon a b hab h.1)⟩
  have hlt : ∀ c, c ∉ I → I < I ⊔ span {c} := fun c hc =>
    lt_of_le_of_ne le_sup_left fun h => hc (h ▸ (le_sup_right : span {c} ≤ I ⊔ span {c})
      (subset_span rfl))
  obtain ⟨FA, nA, hFA, hA⟩ := ih _ (hlt a ha)
  obtain ⟨FB, nB, hFB, hB⟩ := ih _ (hlt b hb)
  refine ⟨FA ∪ FB, nA + nB, fun P hP => ?_, fun x hx => ?_⟩
  · rcases Finset.mem_union.mp hP with hP | hP
    · exact ⟨(hFA P hP).1, le_sup_left.trans (hFA P hP).2⟩
    · exact ⟨(hFB P hP).1, le_sup_left.trans (hFB P hP).2⟩
  · rw [List.ofFn_add, List.prod_append]
    exact mul_mem_of_sup_span hab
      (hA _ fun k P hP => hx _ P (Finset.mem_union_left _ hP))
      (hB _ fun k P hP => hx _ P (Finset.mem_union_right _ hP))

/-- In a semiprime ring, a two-sided ideal all of whose `n`-fold products vanish is zero. -/
theorem eq_zero_of_prod_eq_zero (hR : P_11 R) (K : TwoSidedIdeal R) :
    ∀ n : ℕ, (∀ x : Fin n → R, (∀ k, x k ∈ K) → (List.ofFn x).prod = 0) → ∀ a ∈ K, a = 0 := by
  intro n
  induction n with
  | zero =>
    intro h a _
    have h1 : (1 : R) = 0 := by simpa using h Fin.elim0 fun k => k.elim0
    rw [← mul_one a, h1, mul_zero]
  | succ n ih =>
    intro h
    rcases n with _ | m
    · intro a ha
      simpa using h (fun _ => a) fun _ => ha
    refine ih fun x hx => ?_
    have hyK : (List.ofFn x).prod ∈ K := by
      rw [List.ofFn_succ, List.prod_cons]
      exact K.mul_mem_right _ _ (hx 0)
    refine hR _ fun r => ?_
    have := h (Fin.snoc x (r * (List.ofFn x).prod)) fun k => by
      refine Fin.lastCases ?_ (fun j => ?_) k
      · simpa using K.mul_mem_left r _ hyK
      · simpa using hx j
    rw [List.ofFn_succ', List.prod_concat] at this
    simpa [mul_assoc] using this

end Primes

/-! ### Step 3: assembly -/

/-- A left `R`-module quotient `R ⧸ I` that is Noetherian as a ring is Noetherian over `R`. -/
theorem isNoetherian_quotient (I : Ideal R) [I.IsTwoSided] [IsNoetherianRing (R ⧸ I)] :
    IsNoetherian R (R ⧸ I) := by
  have hsmul : ∀ (r : R) (m : R ⧸ I), Ideal.Quotient.mk I r • m = r • m := by
    intro r m
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective m
    rfl
  let Ψ : Submodule R (R ⧸ I) → Submodule (R ⧸ I) (R ⧸ I) := fun N =>
    { toAddSubmonoid := N.toAddSubmonoid
      smul_mem' := fun q m hm => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
        rw [hsmul]
        exact N.smul_mem r hm }
  let emb : Submodule R (R ⧸ I) ↪o Submodule (R ⧸ I) (R ⧸ I) :=
    OrderEmbedding.ofMapLEIff Ψ fun _ _ => Iff.rfl
  have hwf : WellFounded (fun x y : Submodule (R ⧸ I) (R ⧸ I) => x > y) := wellFounded_gt
  exact isNoetherian_mk (emb.dual.wellFounded hwf)

/-- **McConnell–Robson 13.6.15**: a semiprime PI ring which is right Noetherian is left
Noetherian. -/
theorem isNoetherianRing_of_right (hR : P_11 R) (hpi : P_51 R) [IsNoetherianRing Rᵐᵒᵖ] :
    IsNoetherianRing R := by
  classical
  -- ACC on two-sided ideals
  let emb : TwoSidedIdeal R ↪o Ideal Rᵐᵒᵖ :=
    OrderEmbedding.ofMapLEIff TwoSidedIdeal.asIdealOpposite fun I J =>
      ⟨fun h x hx => by
        have := h (TwoSidedIdeal.mem_asIdealOpposite.mpr hx : op x ∈ _)
        exact TwoSidedIdeal.mem_asIdealOpposite.mp this,
      fun h => TwoSidedIdeal.asIdealOpposite.monotone h⟩
  have hwf : WellFounded (fun x y : Ideal Rᵐᵒᵖ => x > y) := wellFounded_gt
  have : WellFoundedGT (TwoSidedIdeal R) := emb.dual.wellFounded hwf
  obtain ⟨F, n, hF, hprod⟩ := exists_finset_primes (⊥ : TwoSidedIdeal R)
  have hK : ∀ x, (∀ P ∈ F, x ∈ P) → x = 0 := by
    have := eq_zero_of_prod_eq_zero hR (sInf (F : Set (TwoSidedIdeal R))) n fun x hx => by
      simpa using hprod x fun k P hP => (TwoSidedIdeal.mem_sInf (R := R)).mp (hx k) P hP
    exact fun x hx => this x ((TwoSidedIdeal.mem_sInf (R := R)).mpr hx)
  have hfac : ∀ P : F, IsNoetherian R (R ⧸ P.val.asIdeal) := by
    rintro ⟨P, hP⟩
    obtain ⟨hprime, -⟩ := hF P hP
    have hne : P.asIdeal ≠ ⊤ := fun h => hprime.1 (by
      ext x
      simp only [TwoSidedIdeal.mem_top, iff_true]
      rw [← TwoSidedIdeal.mem_asIdeal, h]
      trivial)
    have : Nontrivial (R ⧸ P.asIdeal) := Ideal.Quotient.nontrivial_iff.mpr hne
    have h9 : P_9 (R ⧸ P.asIdeal) := (prime_quotient_iff P).mpr hprime.2
    have h51 : P_51 (R ⧸ P.asIdeal) :=
      P51.P_51_of_surjective _ Ideal.Quotient.mk_surjective hpi
    have : IsNoetherianRing (R ⧸ P.asIdeal)ᵐᵒᵖ :=
      isNoetherianRing_of_surjective Rᵐᵒᵖ _ (RingHom.op (Ideal.Quotient.mk P.asIdeal))
        fun y => by
          obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective y.unop
          exact ⟨op x, congrArg op hx⟩
    have : IsNoetherianRing (R ⧸ P.asIdeal) := isNoetherianRing_of_right_of_P_9 h9 h51
    exact isNoetherian_quotient _
  let f : R →ₗ[R] ((P : F) → R ⧸ P.val.asIdeal) := LinearMap.pi fun P => P.val.asIdeal.mkQ
  have hinj : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).mpr fun x hx => hK x fun P hP => ?_
    have := congrFun hx ⟨P, hP⟩
    simp only [f, LinearMap.pi_apply, Submodule.mkQ_apply, Pi.zero_apply,
      Submodule.Quotient.mk_eq_zero, TwoSidedIdeal.mem_asIdeal] at this
    exact this
  exact isNoetherian_of_injective f hinj

end PISemiprimeNoetherian

end DartLean
