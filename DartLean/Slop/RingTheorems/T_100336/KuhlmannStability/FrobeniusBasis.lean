module

public import TauCeti.FieldTheory.FunctionField.Place.Existence
public import TauCeti.FieldTheory.FunctionField.Place.Zeros

@[expose] public section

/-!
# Frobenius-closed bases of function fields of one variable

`IsFunctionFieldOneVar k F` — `F/k` is finitely generated and algebraic over some `k(t)`.
-/

universe u

namespace DartLean

section

open IsLocalRing

/-- `F/k` is a **function field of one variable**: finitely generated, with a transcendental
element over which it is algebraic. -/
def IsFunctionFieldOneVar (k F : Type u) [Field k] [Field F] [Algebra k F] : Prop :=
  (∃ s : Finset F, IntermediateField.adjoin k (s : Set F) = ⊤) ∧
    ∃ t : F, Transcendental k t ∧ Algebra.IsAlgebraic (IntermediateField.adjoin k {t}) F

end

/-!
## Frobenius-closed bases of function fields

Reference: Kuhlmann's book draft ch. 12 §12.3 (Lemma 12.7, Theorem 12.11) and Kuhlmann 2010
Lemmas 4.7–4.8 (= [K5] Thm 10).

Exported: `exists_frobeniusClosed_basis` — a function field of one variable `F` over an
algebraically closed `k` of characteristic `p` has a `k`-basis `B ∋ 1` with `B^p ⊆ B`.
Consequence used by the normal forms of
`DartLean/Slop/RingTheorems/T_100336/KuhlmannStability/` (Kuhlmann 2010 Lemma 4.8): if
`Σ cᵢ bᵢ ∈ F^p` (`bᵢ ∈ B` distinct,
`cᵢ ≠ 0`) then every `bᵢ ∈ B^p` (`mem_pow_of_sum_eq_pow`).

## Proof

Instead of Kuhlmann's split of `F` into the ring `A` of functions regular away from `P∞` and
the principal parts `F/A`, we use a single filtration: `V e` is the space of functions all of
whose poles have order `≤ e` (`placeFiltration`). It is an exhaustive `ℕ`-filtration by
`k`-subspaces (finitely many poles), `V 0 = k` (no poles ⟹ constant, TauCeti's
`mem_algebraicClosure_iff_forall_mem_integers`), and the Frobenius shifts it exactly:
`x ∈ V e ↔ xᵖ ∈ V (p e)`, more precisely `xᵖ ∈ V e → x ∈ V (e / p)`.

For any such filtration (`FrobeniusFiltration`) and a perfect `k`, pick for each `e ≥ 1` a
complement `Cₑ` of `Uₑ = V (e-1) + (V e ∩ Fᵖ)` in `V e`; then
`B = {1} ∪ {c^{pⁿ} | c ∈ Cₑ, e ≥ 1, n ≥ 0}` is a Frobenius-closed basis
(`FrobeniusFiltration.exists_basis`): by strong induction on `E`, `B ∩ V E` is a basis of `V E`,
because `B ∩ V E = (B ∩ V (E-1)) ∪ (B ∩ V (E/p))ᵖ ∪ C_E` and the Frobenius is an injective
`p`-semilinear map, bijective on scalars.
-/

section FrobeniusLemmas

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {p : ℕ} [Fact p.Prime] [CharP F p]

/-- The `p`-th power of an element of `span S` lies in the span of the `p`-th powers of `S`. -/
theorem pow_mem_span_image_pow {S : Set F} {y : F} (hy : y ∈ Submodule.span k S) :
    y ^ p ∈ Submodule.span k ((· ^ p) '' S) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  induction hy using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [zero_pow hp0]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_pow_char]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_pow]; exact Submodule.smul_mem _ _ hx

/-- Over a field in which every element is a `p`-th power, every element of the span of the
`p`-th powers of `S` is the `p`-th power of an element of `span S`. -/
theorem exists_pow_eq_of_mem_span_image_pow (hk : ∀ c : k, ∃ d, d ^ p = c) {S : Set F} {x : F}
    (hx : x ∈ Submodule.span k ((· ^ p) '' S)) :
    ∃ y ∈ Submodule.span k S, y ^ p = x := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨y, Submodule.subset_span hy, rfl⟩
  | zero => exact ⟨0, zero_mem _, zero_pow hp0⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a + b, add_mem ha hb, add_pow_char a b p⟩
  | smul c x _ hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨d, rfl⟩ := hk c
    exact ⟨d • a, Submodule.smul_mem _ _ ha, smul_pow d a p⟩

/-- Over a field in which every element is a `p`-th power, the `p`-th powers of a linearly
independent set are linearly independent. -/
theorem linearIndepOn_image_pow (hk : ∀ c : k, ∃ d, d ^ p = c) {S : Set F}
    (hS : LinearIndepOn k id S) : LinearIndepOn k id ((· ^ p) '' S) := by
  choose r hr using hk
  have h := hS.map_of_injective_injective r (frobenius F p).toAddMonoidHom
    (fun c hc ↦ by rw [← hr c, hc, zero_pow (Fact.out : p.Prime).ne_zero])
    (fun m hm ↦ pow_eq_zero_iff (Fact.out : p.Prime).ne_zero |>.mp hm)
    (fun c m ↦ by simp [frobenius_def, smul_pow, hr])
  exact LinearIndepOn.id_image (v := fun x : F ↦ x ^ p) h

end FrobeniusLemmas

/-- An exhaustive `ℕ`-filtration of `F` by `k`-subspaces with `V 0 = k`, shifted exactly by the
Frobenius: `x ∈ V e → xᵖ ∈ V (p e)` and `xᵖ ∈ V e → x ∈ V (e / p)`. The model case is
`placeFiltration` (bounded pole orders) on a function field. -/
structure FrobeniusFiltration (k F : Type*) [Field k] [Field F] [Algebra k F] (p : ℕ) where
  /-- The filtration. -/
  V : ℕ → Submodule k F
  mono : Monotone V
  exhaustive : ∀ x, ∃ e, x ∈ V e
  one_mem : (1 : F) ∈ V 0
  exists_algebraMap_eq : ∀ x ∈ V 0, ∃ c : k, algebraMap k F c = x
  pow_mem : ∀ x e, x ∈ V e → x ^ p ∈ V (p * e)
  mem_of_pow_mem : ∀ x e, x ^ p ∈ V e → x ∈ V (e / p)

namespace FrobeniusFiltration

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {p : ℕ} [Fact p.Prime] [CharP F p]
  (𝒱 : FrobeniusFiltration k F p) (hk : ∀ c : k, ∃ d, d ^ p = c)

include hk in
/-- The `p`-th powers of `F`, a `k`-subspace when every element of `k` is a `p`-th power. -/
def frobImage : Submodule k F where
  carrier := {x | ∃ y : F, y ^ p = x}
  zero_mem' := ⟨0, zero_pow (Fact.out : p.Prime).ne_zero⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, add_pow_char a b p⟩
  smul_mem' := by
    rintro c _ ⟨a, rfl⟩
    obtain ⟨d, rfl⟩ := hk c
    exact ⟨d • a, smul_pow d a p⟩

/-- The part of `V e` already accounted for by lower levels and by `p`-th powers. -/
def lower (e : ℕ) : Submodule k F := 𝒱.V (e - 1) ⊔ (𝒱.V e ⊓ frobImage hk)

theorem lower_le (e : ℕ) : 𝒱.lower hk e ≤ 𝒱.V e :=
  sup_le (𝒱.mono (Nat.sub_le e 1)) inf_le_left

omit [Fact p.Prime] [CharP F p] in
theorem mem_of_pow_pow_mem {x : F} {e : ℕ} (n : ℕ) (h : x ^ p ^ n ∈ 𝒱.V e) :
    x ∈ 𝒱.V (e / p ^ n) := by
  induction n generalizing x e with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ, pow_mul] at h
    have := ih (𝒱.mem_of_pow_mem _ _ h)
    rwa [Nat.div_div_eq_div_mul, mul_comm] at this

/-- The core construction: given complements `C e` (`e ≥ 1`) of `lower e` in `V e`, the set
`{1} ∪ {c^{pⁿ}}` is a Frobenius-closed basis. -/
theorem basis_of_complements (C : ℕ → Set F) (hC0 : C 0 = {1})
    (hCV : ∀ e, 1 ≤ e → C e ⊆ 𝒱.V e) (hCli : ∀ e, LinearIndepOn k id (C e))
    (hCdisj : ∀ e, 1 ≤ e → Disjoint (𝒱.lower hk e) (Submodule.span k (C e)))
    (hCspan : ∀ e, 1 ≤ e → 𝒱.V e ≤ 𝒱.lower hk e ⊔ Submodule.span k (C e)) :
    let B : Set F := ⋃ e, ⋃ n, (· ^ p ^ n) '' C e
    1 ∈ B ∧ (∀ b ∈ B, b ^ p ∈ B) ∧ LinearIndepOn k id B ∧ Submodule.span k B = ⊤ ∧
      ∀ b ∈ B, b ≠ 1 → ∃ c ∈ B, (∀ y : F, y ^ p ≠ c) ∧ ∃ n : ℕ, b = c ^ p ^ n := by
  intro B
  have hp := (Fact.out : p.Prime)
  have hp1 : 1 < p := hp.one_lt
  have h1B : (1 : F) ∈ B := Set.mem_iUnion.2 ⟨0, Set.mem_iUnion.2 ⟨0, by simp [hC0]⟩⟩
  have hCB : ∀ e, C e ⊆ B := fun e c hc ↦
    Set.mem_iUnion.2 ⟨e, Set.mem_iUnion.2 ⟨0, ⟨c, hc, by simp⟩⟩⟩
  have hpowB : ∀ b ∈ B, b ^ p ∈ B := by
    intro b hb
    simp only [B, Set.mem_iUnion, Set.mem_image] at hb ⊢
    obtain ⟨e, n, c, hc, rfl⟩ := hb
    exact ⟨e, n + 1, c, hc, by rw [pow_succ, pow_mul]⟩
  -- elements of `C e`, `e ≥ 1`, are nonzero, outside `V (e-1)`, and not `p`-th powers
  have hCne : ∀ e, ∀ c ∈ C e, c ≠ 0 := fun e c hc h0 ↦
    (hCli e).zero_notMem_image ⟨c, hc, by simpa using h0⟩
  have hCnot : ∀ e, 1 ≤ e → ∀ c ∈ C e, c ∉ 𝒱.lower hk e := fun e he c hc hcl ↦
    hCne e c hc ((Submodule.disjoint_def.1 (hCdisj e he)) c hcl (Submodule.subset_span hc))
  -- a `C e`-element lying in `V E` has `e ≤ E`
  have hCle : ∀ e, 1 ≤ e → ∀ c ∈ C e, ∀ E, c ∈ 𝒱.V E → e ≤ E := by
    intro e he c hc E hE
    by_contra! hlt
    exact hCnot e he c hc (Submodule.mem_sup_left (𝒱.mono (by omega) hE))
  -- level zero
  have hB0 : B ∩ 𝒱.V 0 ⊆ {1} := by
    rintro x ⟨hx, hx0⟩
    simp only [B, Set.mem_iUnion, Set.mem_image] at hx
    obtain ⟨e, n, c, hc, rfl⟩ := hx
    rcases Nat.eq_zero_or_pos e with rfl | he
    · rw [hC0] at hc
      simp [Set.mem_singleton_iff.1 hc]
    · have := 𝒱.mem_of_pow_pow_mem n hx0
      rw [Nat.zero_div] at this
      exact absurd (hCle e he c hc 0 this) (by omega)
  -- decomposition of a level
  have hdecomp : ∀ E, 1 ≤ E → ∀ x ∈ B ∩ 𝒱.V E, x ∉ 𝒱.V (E - 1) →
      x ∈ C E ∨ ∃ b ∈ B ∩ 𝒱.V (E / p), b ^ p = x := by
    rintro E hE x ⟨hx, hxE⟩ hxE'
    simp only [B, Set.mem_iUnion, Set.mem_image] at hx
    obtain ⟨e, n, c, hc, rfl⟩ := hx
    cases n with
    | zero =>
      left
      simp only [pow_zero, pow_one] at hxE hxE' ⊢
      rcases Nat.eq_zero_or_pos e with rfl | he
      · rw [hC0] at hc
        rw [Set.mem_singleton_iff.1 hc] at hxE'
        exact absurd (𝒱.mono (Nat.zero_le _) 𝒱.one_mem) hxE'
      · have h1 := hCle e he c hc E hxE
        have h2 : ¬ e ≤ E - 1 := fun h ↦ hxE' (𝒱.mono h (hCV e he hc))
        rwa [show e = E by omega] at hc
    | succ n =>
      right
      refine ⟨c ^ p ^ n, ⟨?_, ?_⟩, by rw [pow_succ, pow_mul]⟩
      · exact Set.mem_iUnion.2 ⟨e, Set.mem_iUnion.2 ⟨n, ⟨c, hc, rfl⟩⟩⟩
      · rw [pow_succ, pow_mul] at hxE
        exact 𝒱.mem_of_pow_mem _ _ hxE
  -- the main induction
  have key : ∀ E, LinearIndepOn k id (B ∩ 𝒱.V E) ∧ 𝒱.V E ≤ Submodule.span k (B ∩ 𝒱.V E) := by
    intro E
    refine Nat.strong_induction_on E fun E ih ↦ ?_
    rcases Nat.eq_zero_or_pos E with rfl | hE
    · refine ⟨(((linearIndepOn_singleton_iff k (v := (id : F → F)) (i := (1 : F))).2 one_ne_zero).mono hB0), ?_⟩
      intro x hx
      obtain ⟨c, rfl⟩ := 𝒱.exists_algebraMap_eq x hx
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨h1B, 𝒱.one_mem⟩)
    have hEp : E / p < E := Nat.div_lt_self hE hp1
    have hEp' : (E - 1) / p < E := lt_of_le_of_lt (Nat.div_le_div_right (by omega)) hEp
    obtain ⟨ihS, ihS'⟩ := ih (E - 1) (by omega)
    obtain ⟨ihT, ihT'⟩ := ih (E / p) hEp
    obtain ⟨-, ihR'⟩ := ih ((E - 1) / p) hEp'
    set S : Set F := B ∩ 𝒱.V (E - 1)
    set D : Set F := (B ∩ 𝒱.V (E / p)) \ (𝒱.V ((E - 1) / p) : Set F)
    set T : Set F := (fun x : F ↦ x ^ p) '' D
    have hpowV : ∀ x e, x ∈ 𝒱.V (e / p) → x ^ p ∈ 𝒱.V e := fun x e hx ↦
      𝒱.mono (Nat.mul_div_le e p) (𝒱.pow_mem _ _ hx)
    have hSV : S ⊆ 𝒱.V (E - 1) := Set.inter_subset_right
    -- `S ∪ T` is independent
    have hD : LinearIndepOn k id D := ihT.mono Set.sdiff_subset
    have hST : LinearIndepOn k id (S ∪ T) := by
      refine ihS.id_union (linearIndepOn_image_pow hk hD) ?_
      rw [Submodule.disjoint_def]
      intro x hxS hxT
      obtain ⟨y, hyD, rfl⟩ := exists_pow_eq_of_mem_span_image_pow hk hxT
      have hyV : y ∈ 𝒱.V ((E - 1) / p) :=
        𝒱.mem_of_pow_mem _ _ (Submodule.span_le.2 hSV hxS)
      have hdisj : Disjoint (Submodule.span k D)
          (Submodule.span k (B ∩ 𝒱.V ((E - 1) / p))) := by
        have hsub : D ∪ (B ∩ 𝒱.V ((E - 1) / p)) ⊆ B ∩ 𝒱.V (E / p) :=
          Set.union_subset Set.sdiff_subset
            (Set.inter_subset_inter_right _ (𝒱.mono (Nat.div_le_div_right (by omega))))
        have h := (linearIndepOn_union_iff (v := id) (R := k) (s := D)
          (t := B ∩ 𝒱.V ((E - 1) / p)) ?_).1 (ihT.mono hsub)
        · simpa using h.2.2
        · rw [Set.disjoint_left]
          rintro z ⟨-, hz⟩ ⟨-, hz'⟩
          exact hz hz'
      have : y = 0 := Submodule.disjoint_def.1 hdisj y hyD (ihR' hyV)
      rw [this, zero_pow hp.ne_zero]
    have hSTlow : Submodule.span k (S ∪ T) ≤ 𝒱.lower hk E := by
      rw [Submodule.span_le, Set.union_subset_iff]
      refine ⟨fun x hx ↦ Submodule.mem_sup_left (hSV hx), ?_⟩
      rintro _ ⟨b, ⟨⟨-, hb⟩, -⟩, rfl⟩
      exact Submodule.mem_sup_right ⟨hpowV _ _ hb, b, rfl⟩
    have hall : LinearIndepOn k id (S ∪ T ∪ C E) :=
      hST.id_union (hCli E) ((hCdisj E hE).mono_left hSTlow)
    have hsub1 : B ∩ 𝒱.V E ⊆ S ∪ T ∪ C E := by
      intro x hx
      by_cases hx' : x ∈ 𝒱.V (E - 1)
      · exact Or.inl (Or.inl ⟨hx.1, hx'⟩)
      rcases hdecomp E hE x hx hx' with h | ⟨b, hb, rfl⟩
      · exact Or.inr h
      · by_cases hbR : b ∈ 𝒱.V ((E - 1) / p)
        · exact absurd (hpowV _ _ hbR) hx'
        · exact Or.inl (Or.inr ⟨b, ⟨hb, hbR⟩, rfl⟩)
    have hsub2 : S ∪ T ∪ C E ⊆ B ∩ 𝒱.V E := by
      refine Set.union_subset (Set.union_subset ?_ ?_) ?_
      · exact Set.inter_subset_inter_right _ (𝒱.mono (Nat.sub_le E 1))
      · rintro _ ⟨b, ⟨⟨hbB, hb⟩, -⟩, rfl⟩
        exact ⟨hpowB b hbB, hpowV _ _ hb⟩
      · exact fun c hc ↦ ⟨hCB E hc, hCV E hE hc⟩
    refine ⟨hall.mono hsub1, ?_⟩
    refine (hCspan E hE).trans (sup_le (sup_le ?_ ?_) ?_)
    · exact ihS'.trans (Submodule.span_mono (hsub2.trans' (by
        intro x hx; exact Or.inl (Or.inl hx))))
    · rintro _ ⟨hxE, y, rfl⟩
      have hy := ihT' (𝒱.mem_of_pow_mem _ _ hxE)
      have := pow_mem_span_image_pow (k := k) hy
      refine Submodule.span_mono ?_ this
      rintro _ ⟨b, hb, rfl⟩
      exact ⟨hpowB b hb.1, hpowV _ _ hb.2⟩
    · exact Submodule.span_mono (fun c hc ↦ ⟨hCB E hc, hCV E hE hc⟩)
  -- assemble
  have hBU : B = ⋃ E, B ∩ 𝒱.V E := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun hx ↦ (𝒱.exhaustive x).imp fun _ h ↦ ⟨hx, h⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
  refine ⟨h1B, hpowB, ?_, ?_, ?_⟩
  · rw [hBU]
    refine linearIndepOn_iUnion_of_directed ?_ fun E ↦ (key E).1
    exact Monotone.directed_le fun a b hab ↦ Set.inter_subset_inter_right _ (𝒱.mono hab)
  · refine eq_top_iff.2 fun x _ ↦ ?_
    obtain ⟨E, hE⟩ := 𝒱.exhaustive x
    exact Submodule.span_mono Set.inter_subset_left ((key E).2 hE)
  · intro b hb hb1
    simp only [B, Set.mem_iUnion, Set.mem_image] at hb
    obtain ⟨e, n, c, hc, rfl⟩ := hb
    rcases Nat.eq_zero_or_pos e with rfl | he
    · rw [hC0, Set.mem_singleton_iff] at hc
      simp [hc] at hb1
    refine ⟨c, hCB e hc, fun y hy ↦ hCnot e he c hc ?_, n, rfl⟩
    exact Submodule.mem_sup_right ⟨hCV e he hc, y, hy⟩

include 𝒱 hk in
/-- A filtration of the right shape admits a Frobenius-closed basis whose elements other than `1`
are `pⁿ`-th powers of elements of the basis that are not `p`-th powers in `F`. -/
theorem exists_basis :
    ∃ B : Set F, 1 ∈ B ∧ (∀ b ∈ B, b ^ p ∈ B) ∧ LinearIndepOn k id B ∧
      Submodule.span k B = ⊤ ∧
      ∀ b ∈ B, b ≠ 1 → ∃ c ∈ B, (∀ y : F, y ^ p ≠ c) ∧ ∃ n : ℕ, b = c ^ p ^ n := by
  choose W hW using fun e ↦ Submodule.exists_isCompl (𝒱.lower hk e)
  choose C' hC'sub hC'span hC'li using
    fun e ↦ exists_linearIndependent k ((W e ⊓ 𝒱.V e : Submodule k F) : Set F)
  let C : ℕ → Set F := fun e ↦ if e = 0 then {1} else C' e
  have hC : ∀ e, 1 ≤ e → C e = C' e := fun e he ↦ ite_eq_right (by omega)
  refine ⟨_, 𝒱.basis_of_complements hk C (by simp [C]) ?_ ?_ ?_ ?_⟩
  · intro e he
    rw [hC e he]
    exact (hC'sub e).trans fun x hx ↦ hx.2
  · intro e
    by_cases he : e = 0
    · simp only [C, he, ite_true]
      exact (linearIndepOn_singleton_iff k (v := (id : F → F)) (i := (1 : F))).2 one_ne_zero
    · simp only [C, he, ite_false]
      exact hC'li e
  · intro e he
    rw [hC e he, hC'span e, Submodule.span_eq]
    exact (hW e).disjoint.mono_right inf_le_left
  · intro e he
    rw [hC e he, hC'span e, Submodule.span_eq, ← sup_inf_assoc_of_le _ (𝒱.lower_le hk e),
      (hW e).sup_eq_top, top_inf_eq]

end FrobeniusFiltration

section Places

open TauCeti

variable (k F : Type*) [Field k] [Field F] [Algebra k F]

/-- Functions all of whose poles have order at most `e`. -/
def placeFiltrationV (e : ℕ) : Submodule k F where
  carrier := {x | ∀ P : Place k F, -(e : ℤ) ≤ P.ord x}
  zero_mem' := fun P ↦ by simp [P.ord_zero]
  add_mem' := by
    intro x y hx hy P
    by_cases hxy : x + y = 0
    · simp [hxy, P.ord_zero]
    · exact (le_min (hx P) (hy P)).trans (P.min_ord_le_ord_add hxy)
  smul_mem' := by
    intro c x hx P
    by_cases hc : c = 0
    · simp [hc, P.ord_zero]
    by_cases hx0 : x = 0
    · simp [hx0, P.ord_zero]
    simp only [Algebra.smul_def]
    rw [P.ord_mul ((map_ne_zero _).2 hc) hx0, P.ord_algebraMap, zero_add]
    exact hx P

variable {k F}

/-- The pole-order filtration of a function field over an algebraically closed field. -/
def placeFiltration [IsAlgClosed k] (hF : IsFunctionField k F) (p : ℕ) [Fact p.Prime] :
    FrobeniusFiltration k F p where
  V := placeFiltrationV k F
  mono := fun e e' h x hx P ↦ by
    have := hx P
    have : (e : ℤ) ≤ e' := by exact_mod_cast h
    omega
  exhaustive := by
    intro x
    classical
    let s := (Place.finite_setOf_ord_neg hF x).toFinset
    refine ⟨s.sup fun P ↦ (-P.ord x).toNat, fun P ↦ ?_⟩
    by_cases hP : P ∈ s
    · have h := Finset.le_sup (f := fun P ↦ (-P.ord x).toNat) hP
      have : ((-P.ord x).toNat : ℤ) ≤ ((s.sup fun P ↦ (-P.ord x).toNat : ℕ) : ℤ) := by
        exact_mod_cast h
      omega
    · have : ¬ P.ord x < 0 := fun h ↦ hP ((Set.Finite.mem_toFinset _).2 h)
      omega
  one_mem := fun P ↦ by simp [P.ord_one]
  exists_algebraMap_eq := by
    intro x hx
    have hx' : x ∈ algebraicClosure k F :=
      (Place.mem_algebraicClosure_iff_forall_mem_integers hF).2 fun P ↦
        P.mem_integers_iff_ord_nonneg.2 (by simpa using hx P)
    rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k F),
      IntermediateField.mem_bot] at hx'
    exact hx'
  pow_mem := by
    intro x e hx P
    have h := hx P
    have hp : (0 : ℤ) ≤ p := Nat.cast_nonneg p
    change -((p * e : ℕ) : ℤ) ≤ P.ord (x ^ p)
    rw [P.ord_pow]
    push_cast
    nlinarith
  mem_of_pow_mem := by
    intro x e hx P
    have h := hx P
    change -(e : ℤ) ≤ P.ord (x ^ p) at h
    change -((e / p : ℕ) : ℤ) ≤ P.ord x
    rw [P.ord_pow] at h
    have hp0 : 0 < p := (Fact.out : p.Prime).pos
    have key : (e : ℤ) < p * ((e / p : ℕ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ e hp0
    by_contra hlt
    have h1 : P.ord x ≤ -((e / p : ℕ) : ℤ) - 1 := by omega
    have hp : (0 : ℤ) < p := by exact_mod_cast hp0
    nlinarith

end Places

/-- The skeleton's notion of a function field of one variable is TauCeti's. -/
theorem IsFunctionFieldOneVar.isFunctionField {k F : Type u} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionFieldOneVar k F) : TauCeti.IsFunctionField k F := by
  obtain ⟨⟨s, hs⟩, t, ht, halg⟩ := hF
  set K := IntermediateField.adjoin k {t}
  have h : IntermediateField.adjoin K (s : Set F) = ⊤ := by
    rw [eq_top_iff, ← IntermediateField.restrictScalars_le_iff (K := k)
      , IntermediateField.restrictScalars_top, ← hs, IntermediateField.adjoin_le_iff]
    exact IntermediateField.subset_adjoin K _
  have : FiniteDimensional K (IntermediateField.adjoin K (s : Set F)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦ (halg.isAlgebraic x).isIntegral
  rw [h] at this
  have : FiniteDimensional K F :=
    (IntermediateField.topEquiv (F := K) (E := F)).toLinearEquiv.finiteDimensional
  exact ht.isFunctionField_adjoin.finite_extension

/-- Frobenius-closed bases exist; moreover every basis element other than `1` is a
`pⁿ`-th power of a basis element that is not a `p`-th power in `F`. -/
theorem exists_frobeniusClosed_basis' (k F : Type u) [Field k] [IsAlgClosed k] [Field F]
    [Algebra k F] (p : ℕ) [Fact p.Prime] [CharP F p] (hF : IsFunctionFieldOneVar k F) :
    ∃ B : Set F, 1 ∈ B ∧ (∀ b ∈ B, b ^ p ∈ B) ∧
      LinearIndependent k (Subtype.val : B → F) ∧ Submodule.span k B = ⊤ ∧
      ∀ b ∈ B, b ≠ 1 → ∃ c ∈ B, (∀ y : F, y ^ p ≠ c) ∧ ∃ n : ℕ, b = c ^ p ^ n :=
  FrobeniusFiltration.exists_basis (placeFiltration hF.isFunctionField p)
    (fun c ↦ IsAlgClosed.exists_pow_nat_eq c (Fact.out : p.Prime).pos)

/-- **Kuhlmann, *Valuation Theory* (book draft), Theorem 12.11; Kuhlmann 2010 Lemma 4.7.**
Frobenius-closed bases exist. -/
theorem exists_frobeniusClosed_basis (k F : Type u) [Field k] [IsAlgClosed k] [Field F]
    [Algebra k F] (p : ℕ) [Fact p.Prime] [CharP F p] (hF : IsFunctionFieldOneVar k F) :
    ∃ B : Set F, 1 ∈ B ∧ (∀ b ∈ B, b ^ p ∈ B) ∧
      LinearIndependent k (Subtype.val : B → F) ∧ Submodule.span k B = ⊤ := by
  obtain ⟨B, h1, h2, h3, h4, -⟩ := exists_frobeniusClosed_basis' k F p hF
  exact ⟨B, h1, h2, h3, h4⟩

/-- **Kuhlmann's book draft Lemma 12.7; Kuhlmann 2010 Lemma 4.8(b).** For a Frobenius-closed basis
`B`, a
`k`-combination of distinct basis elements that is a `p`-th power only involves `p`-th powers of
basis elements. (`PerfectField k` is not needed.) -/
theorem mem_pow_of_sum_eq_pow (k F : Type u) [Field k] [PerfectField k] [Field F] [Algebra k F]
    (p : ℕ) [Fact p.Prime] [CharP F p] (B : Set F) (hB : ∀ b ∈ B, b ^ p ∈ B)
    (hli : LinearIndependent k (Subtype.val : B → F)) (hspan : Submodule.span k B = ⊤)
    (s : Finset B) (c : B → k)
    (hc : ∀ b ∈ s, c b ≠ 0) (y : F) (hy : ∑ b ∈ s, c b • (b : F) = y ^ p) :
    ∀ b ∈ s, ∃ b' ∈ B, (b : F) = b' ^ p := by
  classical
  intro b hb
  by_contra hcon
  push Not at hcon
  let bs : Module.Basis B k F := Module.Basis.mk hli (by rw [Subtype.range_coe, hspan])
  have hbs : ∀ i, bs i = (i : F) := fun i ↦ Module.Basis.mk_apply _ _ _
  let φ : B → B := fun i ↦ ⟨(i : F) ^ p, hB i i.property⟩
  have hy' : y ^ p = ∑ i ∈ (bs.repr y).support, (bs.repr y i) ^ p • bs (φ i) := by
    conv_lhs => rw [← bs.linearCombination_repr y, Finsupp.linearCombination_apply,
      Finsupp.sum, sum_pow_char]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_pow, hbs, hbs]
  have hL : bs.repr (∑ b ∈ s, c b • (b : F)) b = c b := by
    simp_rw [← hbs, map_sum, map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum,
      Finset.sum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    rw [Finset.sum_ite_eq' s b, ite_eq_left hb]
  have hR : bs.repr (y ^ p) b = 0 := by
    rw [hy']
    simp_rw [map_sum, map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.smul_apply, Finsupp.single_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [ite_eq_right]
    · simp
    · intro h
      exact hcon i i.property (by rw [← h])
  exact hc b hb (by rw [← hL, hy, hR])

end DartLean
