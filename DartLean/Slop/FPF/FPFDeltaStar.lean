module

public import DartLean.Slop.Injectivity.InjectiveHull
public import DartLean.Slop.ChainConditions.GoldieDimension
public import DartLean.Slop.Injectivity.PInjective
public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.RingProperties.P_83.Def
public import DartLean.Slop.RingProperties.P_85.Def

@[expose] public section

universe u

namespace DartLean

/-! # Faticoni's embedding theorem for FPF rings

Everything is stated in the left-handed convention:
"FPF" is `P_79.left` (every f.g. faithful *left* module is a generator) and `E` is an injective
hull of `R` as a *left* module over itself.

Source: T. G. Faticoni, *Localization in finite dimensional FPF rings*, Pacific J. Math. 134
(1988) 79–99, Lemma 2.1(b) and Theorem 2.6 ("if `R` is right FPF of finite right uniform
dimension, every f.g. submodule of `E(R_R)` embeds in `R`").  Here in generalized form:
finite uniform dimension of `R` is replaced by
the hypothesis (FD) that *some* f.g. faithful module has finite uniform dimension; the submodule
`X ⊆ E` must have finite uniform dimension.

## Main results

* `PairwiseMeet R M` — any two nonzero submodules of `M` meet (`M` is uniform or zero).
* `isEssential_ker_toSpanSingleton` — (m1): if `W` is uniform and `φ : W → Y` is not injective,
  every element of `φ(W)` is singular (its annihilator is an essential left ideal).
* `exists_injective_comp_single_of_sum` — **Faticoni Lemma 2.1(b)**: if `ψ(∑ᵢ γᵢ(vᵢ))` is not
  singular for maps `γᵢ : ∏ₖ Vₖ → T` (finitely many uniform `Vₖ`), then `ψ ∘ γᵢ` is injective on
  some `Vₖ` for some `i`.
* `MixedFor ι L` — Faticoni's mixed-projection hypothesis (Cor. 2.10) on a left ideal `L`;
  `base`/`main` embed into any such `L`, and `mixedFor_top` gives the case `L = ⊤`.
* `HasUniformFaithfulData R` — the (FD) data: finitely many f.g. uniform-or-zero modules whose
  product is faithful.  `hasUniformFaithfulData_of_faithful` produces it from any f.g. faithful
  module of finite uniform dimension, and `hasUniformFaithfulData_of_P_85` from `P_85.left R`.
* `exists_ker_le` — relative form: over a left FPF ring with (FD), for `E`
  injective containing `R` essentially (via `ι`), every `h : X → E` from a f.g. module whose
  range has finite uniform dimension factors injectively through `R`: some `γ : X → R` has
  `ker γ ≤ ker h`.
* `deltaStar` — an injective `h : X ↪ E` with `X` f.g. of finite uniform
  dimension gives an embedding `X ↪ R`.
* `exists_injective_of_isEssential` — the essential-extension form: a f.g. module `M` of finite
  uniform dimension containing `R` essentially embeds in `R`.  `faticoni` is the case
  (FD) = `P_85.left R` (Faticoni 1988, Thm 2.6).
* `exists_pushout`, `injective_of_forall_retraction` — Baer's criterion without injective hulls:
  `R` is left self-injective as soon as every f.g. essential extension `R ↪ M` retracts.
* `injective_of_P_83` and `injective_of_P_95` — left FPF ∧ finite left uniform dimension ∧
  (left co-Hopfian, resp. left P-injective) ⟹ left self-injective.

## Proof of the embedding theorem (no decomposition of `E`)

Faticoni decomposes `E` into indecomposable injectives and changes complements one summand at a
time.  We only decompose the injective hull `A` of `X` inside `E`, and keep, instead of a
complement, a submodule `B` *disjoint* from `A` that the image must avoid (`main`).  By induction
on the length of independent chains in `A`:

* split `A = A₁ ⊕ A₂` with `A₁` uniform and both injective (`exists_split`);
* the uniform case (`base`, avoiding `A₂ ⊔ B`) gives `γ₁` on the `A₁`-component of `X`, with
  image `S` disjoint from `A₂ ⊔ B`;
* the induction hypothesis on `A₂` (avoiding `S ⊔ B`) gives `γ₂` on the `A₂`-component;
* `γ₁ + γ₂` works, because the image of `γ₂` misses `S ⊔ B`.

The uniform case is Faticoni's "Step 1" with the (FD) pieces `Nₖ`: every `Nₖ` that embeds in `A`
is replaced by the uniform module `φₖ(Nₖ) + X ⊆ A`; the product is still faithful, hence a
generator; Lemma 2.1(b) applied to a retraction `ρ : E → A` killing `B` picks a summand on which
`ρ ∘ γ` is injective, and it cannot be an `Nₖ` that does not embed in `A`.  Only `P_79.left` is
used, never Faticoni's Lemma 2.4(b) (whose proof needs finite dimension).
-/

namespace FPFDeltaStar

open Module

section Generic

variable {R : Type u} [Ring R]

/-- Any two nonzero submodules of `M` meet: `M` is uniform, or zero. -/
def PairwiseMeet (R : Type u) [Ring R] (M : Type*) [AddCommGroup M] [Module R M] : Prop :=
  ∀ K L : Submodule R M, K ≠ ⊥ → L ≠ ⊥ → K ⊓ L ≠ ⊥

/-- A module embedding into a uniform submodule `A` (or any submodule in which nonzero
submodules meet) has `PairwiseMeet`. -/
theorem pairwiseMeet_of_injective {V M : Type*} [AddCommGroup V] [Module R V] [AddCommGroup M]
    [Module R M] {g : V →ₗ[R] M} (hg : Function.Injective g) {A : Submodule R M}
    (hA : ∀ K L : Submodule R M, K ≤ A → L ≤ A → K ≠ ⊥ → L ≠ ⊥ → K ⊓ L ≠ ⊥)
    (hle : LinearMap.range g ≤ A) : PairwiseMeet R V := by
  intro K L hK hL hKL
  refine hA _ _ (LinearMap.map_le_range.trans hle) (LinearMap.map_le_range.trans hle)
    ((map_ne_bot_iff hg).mpr hK) ((map_ne_bot_iff hg).mpr hL) ?_
  rw [← Submodule.map_inf g hg, hKL, Submodule.map_bot]

/-- A module with an injective map to a module with `PairwiseMeet` has `PairwiseMeet`. -/
theorem PairwiseMeet.of_injective {V M : Type*} [AddCommGroup V] [Module R V] [AddCommGroup M]
    [Module R M] (hM : PairwiseMeet R M) {g : V →ₗ[R] M} (hg : Function.Injective g) :
    PairwiseMeet R V :=
  pairwiseMeet_of_injective hg (A := ⊤) (fun K L _ _ => hM K L) le_top

/-- A finite intersection of essential submodules is essential. -/
theorem isEssential_finset_inf {M ι : Type*} [AddCommGroup M] [Module R M] (s : Finset ι)
    (N : ι → Submodule R M) (h : ∀ i ∈ s, IsEssential (N i)) : IsEssential (s.inf N) :=
  Finset.inf_induction isEssential_top (fun _ h₁ _ h₂ => essential_inf h₁ h₂) h

/-- **A non-injective map out of a uniform module has singular image.**  If `W` is uniform
and `φ : W → Y` is not injective, then for every `w` the annihilator of `φ w` is an essential left
ideal: for `I ≠ 0`, either `I w = 0`, or `I w` meets `ker φ ≠ 0`. -/
theorem isEssential_ker_toSpanSingleton {W Y : Type*} [AddCommGroup W] [Module R W]
    [AddCommGroup Y] [Module R Y] (hW : PairwiseMeet R W) {φ : W →ₗ[R] Y}
    (hφ : ¬ Function.Injective φ) (w : W) :
    IsEssential (LinearMap.ker (LinearMap.toSpanSingleton R Y (φ w))) := by
  intro I hI hcon
  have hK : LinearMap.ker φ ≠ ⊥ := fun h => hφ (LinearMap.ker_eq_bot.mp h)
  by_cases hL : I.map (LinearMap.toSpanSingleton R W w) = ⊥
  · refine hI (le_bot_iff.mp ?_)
    rw [← hcon]
    intro r hr
    refine ⟨?_, hr⟩
    have h0 : r • w = 0 := by
      have := Submodule.mem_map_of_mem (f := LinearMap.toSpanSingleton R W w) hr
      rw [hL, Submodule.mem_bot] at this
      simpa using this
    change LinearMap.toSpanSingleton R Y (φ w) r = 0
    rw [LinearMap.toSpanSingleton_apply, ← map_smul, h0, map_zero]
  · obtain ⟨z, ⟨⟨r, hr, rfl⟩, hzK⟩, hz0⟩ := (Submodule.ne_bot_iff _).mp (hW _ _ hL hK)
    have hmem : r ∈ LinearMap.ker (LinearMap.toSpanSingleton R Y (φ w)) ⊓ I := by
      refine ⟨?_, hr⟩
      have hzK' : φ (r • w) = 0 := hzK
      change LinearMap.toSpanSingleton R Y (φ w) r = 0
      rw [LinearMap.toSpanSingleton_apply, ← map_smul]
      exact hzK'
    rw [hcon, Submodule.mem_bot] at hmem
    exact hz0 (by rw [hmem, LinearMap.toSpanSingleton_apply, zero_smul])

/-- **Faticoni 1988, Lemma 2.1(b), with an arbitrary target.**  Let `∏ₖ Vₖ` be a finite product
of uniform-or-zero modules, `γᵢ : ∏ₖ Vₖ → T` finitely many maps, and `ψ : T → Y` such that
`ψ(∑ᵢ γᵢ(vᵢ))` is not singular.  Then for some `g : ∏ₖ Vₖ → T` (one of the `γᵢ`) and some `k`,
`ψ ∘ g` is injective on the summand `Vₖ`. -/
theorem exists_injective_comp_single_of_sum {ι : Type*} [Finite ι] [DecidableEq ι]
    (V : ι → Type*) [∀ k, AddCommGroup (V k)] [∀ k, Module R (V k)]
    (hV : ∀ k, PairwiseMeet R (V k)) {T : Type*} [AddCommGroup T] [Module R T] {n : ℕ}
    (γ : Fin n → (((k : ι) → V k) →ₗ[R] T)) (v : Fin n → ((k : ι) → V k))
    {Y : Type*} [AddCommGroup Y] [Module R Y] (ψ : T →ₗ[R] Y)
    (hψ : ¬ IsEssential (LinearMap.ker (LinearMap.toSpanSingleton R Y (ψ (∑ i, γ i (v i)))))) :
    ∃ (g : ((k : ι) → V k) →ₗ[R] T) (k : ι),
      Function.Injective (ψ ∘ₗ g ∘ₗ LinearMap.single R V k) := by
  classical
  have := Fintype.ofFinite ι
  by_contra hall
  push Not at hall
  let y : Fin n × ι → Y := fun p => ψ (γ p.1 (LinearMap.single R V p.2 (v p.1 p.2)))
  have hsum : ∑ i, γ i (v i) = ∑ i, ∑ k, γ i (LinearMap.single R V k (v i k)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_sum]
    congr 1
    change v i = ∑ k, Pi.single k (v i k)
    rw [Finset.univ_sum_single]
  have hess : IsEssential (Finset.univ.inf fun p : Fin n × ι =>
      LinearMap.ker (LinearMap.toSpanSingleton R Y (y p))) :=
    isEssential_finset_inf _ _ fun p _ =>
      isEssential_ker_toSpanSingleton (hV p.2) (hall (γ p.1) p.2) (v p.1 p.2)
  refine hψ (hess.mono fun r hr => ?_)
  have hr' : ∀ p : Fin n × ι, r • y p = 0 := fun p => by
    have := (Finset.inf_le (Finset.mem_univ p) : Finset.univ.inf (fun p : Fin n × ι =>
      LinearMap.ker (LinearMap.toSpanSingleton R Y (y p))) ≤ _) hr
    simpa [LinearMap.mem_ker] using this
  rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, hsum, map_sum, Finset.smul_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_sum, Finset.smul_sum]
  exact Finset.sum_eq_zero fun k _ => hr' (i, k)

/-- A module receiving an injective map from a faithful module is faithful. -/
theorem faithfulSMul_of_injective {M W : Type*} [AddCommGroup M] [Module R M] [AddCommGroup W]
    [Module R W] [FaithfulSMul R M] {e : M →ₗ[R] W} (he : Function.Injective e) :
    FaithfulSMul R W :=
  ⟨fun {r₁ r₂} h => FaithfulSMul.eq_of_smul_eq_smul (α := M) fun m =>
    he (by rw [map_smul, map_smul, h])⟩

/-- Independent chains pull back along an injective map, from inside its range. -/
theorem hasIndepChain_comap {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] {f : M →ₗ[R] N} (hf : Function.Injective f) :
    ∀ {m : ℕ} {A : Submodule R N}, HasIndepChain m A → A ≤ LinearMap.range f →
      HasIndepChain m (A.comap f) := by
  intro m
  induction m with
  | zero => intros; trivial
  | succ m ih =>
      intro A hA hAf
      obtain ⟨V, W, hV0, hVA, hWA, hd, hW⟩ := hA
      refine ⟨V.comap f, W.comap f, ?_, Submodule.comap_mono hVA, Submodule.comap_mono hWA, ?_,
        ih hW (hWA.trans hAf)⟩
      · obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff V).mp hV0
        obtain ⟨y, rfl⟩ := hAf (hVA hx)
        exact (Submodule.ne_bot_iff _).mpr ⟨y, hx, fun h => hx0 (by rw [h, map_zero])⟩
      · rw [disjoint_iff, ← Submodule.comap_inf, disjoint_iff.mp hd, Submodule.comap_bot,
          LinearMap.ker_eq_bot.mpr hf]

/-- A module of finite uniform dimension has a bound on its independent chains, transported to
the range of an injective map. -/
theorem not_hasIndepChain_range {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (hM : HasFiniteUniformDimension R M) {f : M →ₗ[R] N}
    (hf : Function.Injective f) : ¬ HasIndepChain ((udim R M).toNat + 1) (LinearMap.range f) := by
  intro hc
  have h1 := hasIndepChain_comap hf hc le_rfl
  have htop : (LinearMap.range f).comap f = ⊤ :=
    eq_top_iff.mpr fun x _ => LinearMap.mem_range_self f x
  rw [htop] at h1
  have h2 := (hasIndepChain_le_udim h1).trans (udim_eq_toNat hM).le
  norm_cast at h2
  omega

/-- A bound on independent chains gives finite uniform dimension. -/
theorem hasFiniteUniformDimension_of_not_hasIndepChain {M : Type*} [AddCommGroup M] [Module R M]
    {n : ℕ} (h : ¬ HasIndepChain n (⊤ : Submodule R M)) : HasFiniteUniformDimension R M :=
  fun ⟨_, h0, hi⟩ => h (hasIndepChain_top_of_iSupIndep h0 hi n)

/-- **An essential extension of a module of finite uniform dimension has finite uniform
dimension.** -/
theorem hasFiniteUniformDimension_of_isEssential {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (hM : HasFiniteUniformDimension R M) {f : M →ₗ[R] N}
    (hf : Function.Injective f) (hess : IsEssential (LinearMap.range f)) :
    HasFiniteUniformDimension R N :=
  hasFiniteUniformDimension_of_not_hasIndepChain (n := (udim R M).toNat + 1) fun hc =>
    not_hasIndepChain_range hM hf (hc.of_isEssentialIn (isEssentialIn_top_iff.mpr hess))

/-- Every nonzero submodule without long independent chains contains a uniform submodule
(relative form of `exists_isUniformSubmodule`, with no finiteness of the ambient module). -/
theorem exists_isUniformSubmodule_le {M : Type*} [AddCommGroup M] [Module R M] :
    ∀ (n : ℕ) {A : Submodule R M}, ¬ HasIndepChain n A → A ≠ ⊥ →
      ∃ U : Submodule R M, U ≤ A ∧ IsUniformSubmodule U := by
  intro n
  induction n with
  | zero => intro A h _; exact absurd trivial h
  | succ n ih =>
      intro A h hA
      by_cases hu : IsUniformSubmodule A
      · exact ⟨A, le_rfl, hu⟩
      · have : ∃ K L : Submodule R M, K ≤ A ∧ L ≤ A ∧ K ≠ ⊥ ∧ L ≠ ⊥ ∧ K ⊓ L = ⊥ := by
          by_contra hc
          push Not at hc
          exact hu ⟨hA, fun K L hK hL hK0 hL0 => hc K L hK hL hK0 hL0⟩
        obtain ⟨K, L, hK, hL, hK0, hL0, hKL⟩ := this
        have hn : ¬ HasIndepChain n K := fun hc => h (by
          have := HasIndepChain.add (disjoint_iff.mpr (by rw [inf_comm]; exact hKL))
            (hasIndepChain_one_iff.mpr hL0) hc
          rw [Nat.add_comm] at this
          exact this.mono (sup_le hL hK))
        obtain ⟨U, hUK, hU⟩ := ih hn hK0
        exact ⟨U, hUK.trans hK, hU⟩

end Generic

section Injective

variable {R : Type u} [Ring R] {E : Type u} [AddCommGroup E] [Module R E]

/-- A retraction onto an injective submodule `A` that kills a given submodule `B` disjoint from
`A`. -/
theorem exists_retraction {A B : Submodule R E} (hA : Module.Injective R A) (hAB : Disjoint A B) :
    ∃ ρ : E →ₗ[R] A, (∀ a : A, ρ a = a) ∧ ∀ b ∈ B, ρ b = 0 := by
  have hinj : Function.Injective (A.subtype.coprod B.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨a, b⟩ h
    simp only [LinearMap.coprod_apply, Submodule.coe_subtype] at h
    have ha : (a : E) ∈ A ⊓ B := ⟨a.property, by
      rw [show (a : E) = -(b : E) from eq_neg_of_add_eq_zero_left h]; exact neg_mem b.property⟩
    have ha0 : (a : E) = 0 := by simpa using hAB.le_bot ha
    have hb0 : (b : E) = 0 := by rw [ha0, zero_add] at h; exact h
    simp [Prod.ext_iff, Subtype.ext_iff, ha0, hb0]
  obtain ⟨ρ, hρ⟩ := hA.out _ hinj (LinearMap.fst R A B)
  exact ⟨ρ, fun a => by simpa using hρ (a, 0), fun b hb => by simpa using hρ (0, ⟨b, hb⟩)⟩

/-- **Splitting off a uniform injective summand.**  If `A ≤ E` is injective and contains a uniform
`U`, then `A = A₁ ⊕ A₂` with `A₁` uniform and both summands injective; `q₁`, `q₂` are the two
component maps `A → E`. -/
theorem exists_split {A U : Submodule R E} (hA : Module.Injective R A) (hUA : U ≤ A)
    (hU : IsUniformSubmodule U) :
    ∃ (A₁ A₂ : Submodule R E) (q₁ q₂ : A →ₗ[R] E),
      IsUniformSubmodule A₁ ∧ Module.Injective R A₁ ∧ Module.Injective R A₂ ∧
      Disjoint A₁ A₂ ∧ A₁ ⊔ A₂ = A ∧ (∀ a, q₁ a ∈ A₁) ∧ (∀ a, q₂ a ∈ A₂) ∧
      ∀ a, q₁ a + q₂ a = a := by
  obtain ⟨E₁, hUE, -, ⟨E₂, hc⟩, hE₁⟩ :=
    exists_isCompl_isEssentialIn_of_injective hA (U.comap A.subtype)
  have hE₂ : Module.Injective R E₂ := injective_of_isCompl hA hc.symm
  refine ⟨E₁.map A.subtype, E₂.map A.subtype, A.subtype ∘ₗ E₁.projection E₂ hc,
    A.subtype ∘ₗ E₂.projection E₁ hc.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := hUE.map A.injective_subtype
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr hUA] at h1
    exact hU.of_isEssentialIn h1
  · exact injective_of_linearEquiv (Submodule.equivMapOfInjective _ A.injective_subtype E₁) hE₁
  · exact injective_of_linearEquiv (Submodule.equivMapOfInjective _ A.injective_subtype E₂) hE₂
  · exact Submodule.disjoint_map A.injective_subtype hc.disjoint
  · rw [← Submodule.map_sup, hc.sup_eq_top, Submodule.map_top, Submodule.range_subtype]
  · intro a; exact Submodule.mem_map_of_mem (Submodule.projection_apply_mem hc a)
  · intro a; exact Submodule.mem_map_of_mem (Submodule.projection_apply_mem hc.symm a)
  · intro a
    simp only [LinearMap.comp_apply, ← map_add, Submodule.projection_add_projection_eq_self]
    rfl

/-- **Decomposition into uniform pieces.**  An injective `A ≤ E` without independent chains of
length `n` admits finitely many maps `pₖ : A → E`, each landing in a uniform submodule, that
jointly separate points. -/
theorem exists_uniform_family :
    ∀ (n : ℕ) (A : Submodule R E), Module.Injective R A → ¬ HasIndepChain n A →
      ∃ (t : ℕ) (p : Fin t → (A →ₗ[R] E)),
        (∀ k, ∃ U : Submodule R E, IsUniformSubmodule U ∧ LinearMap.range (p k) ≤ U) ∧
        ∀ a, (∀ k, p k a = 0) → a = 0 := by
  intro n
  induction n with
  | zero => intro A _ h; exact absurd trivial h
  | succ n ih =>
      intro A hA hn
      by_cases hA0 : A = ⊥
      · refine ⟨0, Fin.elim0, fun k => k.elim0, fun a _ => ?_⟩
        have := a.property
        simp only [hA0, Submodule.mem_bot] at this
        exact Subtype.ext this
      obtain ⟨U, hUA, hU⟩ := exists_isUniformSubmodule_le (n + 1) hn hA0
      obtain ⟨A₁, A₂, q₁, q₂, hA₁u, -, hA₂, hd, hsup, hq₁, hq₂, hq⟩ := exists_split hA hUA hU
      have hn₂ : ¬ HasIndepChain n A₂ := fun hc => hn (by
        have := HasIndepChain.add hd (hasIndepChain_one_iff.mpr hA₁u.ne_bot) hc
        rwa [Nat.add_comm, hsup] at this)
      obtain ⟨t, p, hpU, hp0⟩ := ih A₂ hA₂ hn₂
      let q₂' : A →ₗ[R] A₂ := LinearMap.codRestrict A₂ q₂ hq₂
      refine ⟨t + 1, Fin.cons (α := fun _ => A →ₗ[R] E) q₁ fun k => p k ∘ₗ q₂', ?_, ?_⟩
      · intro k
        refine Fin.cases ?_ (fun k => ?_) k
        · exact ⟨A₁, hA₁u, by rintro _ ⟨a, rfl⟩; exact hq₁ a⟩
        · obtain ⟨V, hV, hpV⟩ := hpU k
          refine ⟨V, hV, ?_⟩
          simp only [Fin.cons_succ]
          exact (LinearMap.range_comp_le_range _ _).trans hpV
      · intro a ha
        have h1 : q₁ a = 0 := by simpa using ha 0
        have h2 : q₂' a = 0 := hp0 _ fun k => by simpa using ha k.succ
        have h2' : q₂ a = 0 := congrArg Subtype.val h2
        apply Subtype.ext
        rw [← hq a, h1, h2', add_zero, Submodule.coe_zero]

end Injective

section DeltaStar

variable {R : Type u} [Ring R]

/-- The (FD) data: finitely many f.g. modules, each uniform or zero, whose
product is faithful.  By `hasUniformFaithfulData_of_faithful` it exists as soon as some f.g.
faithful module has finite uniform dimension. -/
def HasUniformFaithfulData (R : Type u) [Ring R] : Prop :=
  ∃ (t : ℕ) (N : Fin t → Type u) (_ : ∀ k, AddCommGroup (N k)) (_ : ∀ k, Module R (N k)),
    (∀ k, PairwiseMeet R (N k)) ∧ (∀ k, Module.Finite R (N k)) ∧
      FaithfulSMul R ((k : Fin t) → N k)

/-- A f.g. faithful module of finite uniform dimension yields the
(FD) data: decompose its injective hull into uniform pieces and take the projections of `N`. -/
theorem hasUniformFaithfulData_of_faithful {N : Type u} [AddCommGroup N] [Module R N]
    [Module.Finite R N] [FaithfulSMul R N] (hN : HasFiniteUniformDimension R N) :
    HasUniformFaithfulData R := by
  obtain ⟨E, _, _, ι, hhull⟩ := exists_isInjectiveHull (R := R) N
  have hTop : Module.Injective R (⊤ : Submodule R E) :=
    injective_of_linearEquiv Submodule.topEquiv.symm hhull.injective_module
  have hn : ¬ HasIndepChain ((udim R N).toNat + 1) (⊤ : Submodule R E) := fun hc =>
    not_hasIndepChain_range hN hhull.injective_map
      (hc.of_isEssentialIn (isEssentialIn_top_iff.mpr hhull.essential_range))
  obtain ⟨t, p, hpU, hp0⟩ := exists_uniform_family _ ⊤ hTop hn
  let ι' : N →ₗ[R] (⊤ : Submodule R E) := LinearMap.codRestrict ⊤ ι fun _ => trivial
  refine ⟨t, fun k => LinearMap.range (p k ∘ₗ ι'), fun _ => inferInstance,
    fun _ => inferInstance, fun k => ?_, fun _ => inferInstance, ?_⟩
  · obtain ⟨U, hU, hpU⟩ := hpU k
    refine pairwiseMeet_of_injective (Submodule.injective_subtype _) hU.2 ?_
    rw [Submodule.range_subtype]
    exact (LinearMap.range_comp_le_range _ _).trans hpU
  · refine faithfulSMul_of_injective (M := N)
      (e := LinearMap.pi fun k => (p k ∘ₗ ι').rangeRestrict) ?_
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h1 : ι' x = 0 := hp0 _ fun k => by
      have := congrFun hx k
      simpa [Subtype.ext_iff] using this
    have h2 : ι x = 0 := congrArg Subtype.val h1
    exact hhull.injective_map (by rw [h2, map_zero])

/-- (FD) for `R` itself: finite left uniform dimension of `R`. -/
theorem hasUniformFaithfulData_of_P_85 (h : P_85.left R) : HasUniformFaithfulData R :=
  hasUniformFaithfulData_of_faithful (N := R) h

variable {E : Type u} [AddCommGroup E] [Module R E]

/-- **The mixed-projection hypothesis of Faticoni's Cor. 2.10**, for a left ideal `L` of `R`
sitting in `E` via `ι`: for every map `ρ : E → Y` with `ρ(ι 1)` not singular, some `ρ(ι ℓ)` with
`ℓ ∈ L` is not singular. -/
def MixedFor (ι : R →ₗ[R] E) (L : Submodule R R) : Prop :=
  ∀ (Y : Type u) [AddCommGroup Y] [Module R Y] (ρ : E →ₗ[R] Y),
    ¬ IsEssential (LinearMap.ker (LinearMap.toSpanSingleton R Y (ρ (ι 1)))) →
    ∃ ℓ ∈ L, ¬ IsEssential (LinearMap.ker (LinearMap.toSpanSingleton R Y (ρ (ι ℓ))))

/-- `R` itself has mixed projections: take `ℓ = 1`. -/
theorem mixedFor_top (ι : R →ₗ[R] E) : MixedFor ι ⊤ :=
  fun _ _ _ _ h => ⟨1, Submodule.mem_top, h⟩

/-- The uniform case of the embedding theorem (Faticoni's "Step 1", the "same uniform injective"
trick), with target a left ideal `L` with `MixedFor ι L` (Faticoni Cor. 2.10; `L = ⊤` gives
`deltaStar`).
`A ≤ E` is uniform and injective, `B` is disjoint from `A`, and `h : X → E` lands in `A`.  Then
some `γ : X → L` has `ker γ ≤ ker h` and image (inside `E`) disjoint from `B`.  The FPF generator
`F : Wⁿ ↠ R` produces maps `W → L` through right multiplication by the `ℓ ∈ L` that `MixedFor`
provides. -/
theorem base (hfpf : P_79.{u}.left R) {t : ℕ} (N : Fin t → Type u) [∀ k, AddCommGroup (N k)]
    [∀ k, Module R (N k)] (hNpm : ∀ k, PairwiseMeet R (N k))
    (hNfin : ∀ k, Module.Finite R (N k)) (hNfaith : FaithfulSMul R ((k : Fin t) → N k))
    {ι : R →ₗ[R] E} (hι : Function.Injective ι) (hess : IsEssential (LinearMap.range ι))
    {L : Submodule R R} (hmix : MixedFor ι L)
    {A B : Submodule R E} (hA : Module.Injective R A) (hAu : IsUniformSubmodule A)
    (hAB : Disjoint A B) {X : Type u} [AddCommGroup X] [Module R X] [Module.Finite R X]
    (h : X →ₗ[R] E) (hXA : LinearMap.range h ≤ A) :
    ∃ γ : X →ₗ[R] L, (∀ x, γ x = 0 → h x = 0) ∧
      Disjoint (LinearMap.range (ι ∘ₗ L.subtype ∘ₗ γ)) B := by
  classical
  by_cases hX0 : LinearMap.range h = ⊥
  · refine ⟨0, fun x _ => ?_, by simp⟩
    have : h x ∈ LinearMap.range h := LinearMap.mem_range_self h x
    rw [hX0, Submodule.mem_bot] at this
    exact this
  obtain ⟨ρ, hρA, hρB⟩ := exists_retraction hA hAB
  set Xb := LinearMap.range h with hXb
  have hXbfg : Xb.FG := by
    rw [hXb, LinearMap.range_eq_map]; exact (Module.Finite.fg_top).map h
  -- the indices whose piece embeds in `A`, with chosen embeddings
  let I : Fin t → Prop := fun k => ∃ φ : N k →ₗ[R] E, Function.Injective φ ∧
    LinearMap.range φ ≤ A
  let φ : ∀ k, N k →ₗ[R] E := fun k => if hk : I k then hk.choose else 0
  have hφ : ∀ k, I k → Function.Injective (φ k) ∧ LinearMap.range (φ k) ≤ A := fun k hk => by
    simp only [φ, hk, ↓reduceDIte]; exact hk.choose_spec
  -- the modified generator pieces `Vₖ ≤ Nₖ × E`
  let V : ∀ k, Submodule R (N k × E) := fun k =>
    if I k then (LinearMap.range (φ k) ⊔ Xb).map (LinearMap.inr R (N k) E)
    else LinearMap.range (LinearMap.inl R (N k) E)
  have hVin : ∀ k, I k → ∀ e ∈ LinearMap.range (φ k) ⊔ Xb, ((0 : N k), e) ∈ V k :=
    fun k hk e he => by simp only [V, hk, ↓reduceIte]; exact ⟨e, he, rfl⟩
  have hVout : ∀ k, ¬ I k → ∀ n : N k, (n, (0 : E)) ∈ V k :=
    fun k hk n => by simp only [V, hk, ↓reduceIte]; exact ⟨n, rfl⟩
  have hVin' : ∀ k, I k → ∀ p ∈ V k, p.1 = 0 ∧ p.2 ∈ LinearMap.range (φ k) ⊔ Xb := by
    intro k hk p hp
    simp only [V, hk, ↓reduceIte] at hp
    obtain ⟨e, he, rfl⟩ := hp
    exact ⟨rfl, he⟩
  have hVout' : ∀ k, ¬ I k → ∀ p ∈ V k, p.2 = 0 := by
    intro k hk p hp
    simp only [V, hk, ↓reduceIte] at hp
    obtain ⟨n, rfl⟩ := hp
    rfl
  have hsupA : ∀ k, I k → LinearMap.range (φ k) ⊔ Xb ≤ A := fun k hk => sup_le (hφ k hk).2 hXA
  have hVpm : ∀ k, PairwiseMeet R (V k) := by
    intro k
    by_cases hk : I k
    · refine pairwiseMeet_of_injective (g := LinearMap.snd R (N k) E ∘ₗ (V k).subtype) ?_
        hAu.2 ?_
      · intro p q hpq
        have h1 := (hVin' k hk p p.property).1
        have h2 := (hVin' k hk q q.property).1
        exact Subtype.ext (Prod.ext (h1.trans h2.symm) hpq)
      · rintro _ ⟨p, rfl⟩
        exact hsupA k hk (hVin' k hk p p.property).2
    · refine (hNpm k).of_injective (g := LinearMap.fst R (N k) E ∘ₗ (V k).subtype) ?_
      intro p q hpq
      exact Subtype.ext (Prod.ext hpq ((hVout' k hk p p.property).trans (hVout' k hk q q.property).symm))
  have hVfin : ∀ k, Module.Finite R (V k) := by
    intro k
    rw [Module.Finite.iff_fg]
    by_cases hk : I k
    · simp only [V, hk, ↓reduceIte]
      refine Submodule.FG.map _ (Submodule.FG.sup ?_ hXbfg)
      rw [LinearMap.range_eq_map]; exact (Module.Finite.fg_top).map _
    · simp only [V, hk, ↓reduceIte]
      rw [LinearMap.range_eq_map]; exact (Module.Finite.fg_top).map _
  -- the generator `W = ∏ₖ Vₖ`
  let W := (k : Fin t) → V k
  let σk : ∀ k, N k →ₗ[R] V k := fun k =>
    if hk : I k then LinearMap.codRestrict (V k) (LinearMap.inr R (N k) E ∘ₗ φ k)
      (fun n => hVin k hk _ (Submodule.mem_sup_left (LinearMap.mem_range_self _ n)))
    else LinearMap.codRestrict (V k) (LinearMap.inl R (N k) E) (fun n => hVout k hk n)
  have hσk : ∀ k, Function.Injective (σk k) := by
    intro k a b hab
    by_cases hk : I k
    · simp only [σk, hk, ↓reduceDIte] at hab
      have := congrArg (fun p : V k => (p : N k × E).2) hab
      exact (hφ k hk).1 this
    · simp only [σk, hk, ↓reduceDIte] at hab
      exact congrArg (fun p : V k => (p : N k × E).1) hab
  let σ : ((k : Fin t) → N k) →ₗ[R] W := LinearMap.pi fun k => σk k ∘ₗ LinearMap.proj k
  have hσ : Function.Injective σ := fun a b hab => funext fun k =>
    hσk k (congrFun hab k)
  have hWfin : Module.Finite R W := Module.Finite.pi
  have hWfaith : FaithfulSMul R W := faithfulSMul_of_injective hσ
  obtain ⟨n, F, hF⟩ := hfpf W hWfin hWfaith
  -- `ρ(ι 1)` is not singular, hence (mixed hypothesis) neither is some `ρ(ι ℓ)`
  have hψ1 : ¬ IsEssential (LinearMap.ker (LinearMap.toSpanSingleton R A (ρ (ι 1)))) := by
    intro hk
    obtain ⟨z, ⟨⟨r, rfl⟩, hzA⟩, hz0⟩ := (Submodule.ne_bot_iff _).mp (hess A hAu.ne_bot)
    have hr0 : r ≠ 0 := fun h => hz0 (by rw [h, map_zero])
    have hspan : Submodule.span R {r} ≠ ⊥ := by simpa [Submodule.span_singleton_eq_bot] using hr0
    obtain ⟨w, ⟨hwker, hwspan⟩, hw0⟩ := (Submodule.ne_bot_iff _).mp (hk _ hspan)
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hwspan
    have hmem : ι (s • r) ∈ A := by rw [map_smul]; exact A.smul_mem s hzA
    have h1 : (ρ (ι (s • r)) : E) = ι (s • r) := congrArg Subtype.val (hρA ⟨_, hmem⟩)
    have h2 : ρ (ι (s • r)) = 0 := by
      have hw : (s • r) • ρ (ι 1) = 0 := hwker
      rw [← map_smul, ← map_smul, smul_eq_mul, mul_one] at hw
      exact hw
    rw [h2, Submodule.coe_zero] at h1
    exact hw0 (hι (by rw [← h1, map_zero]))
  obtain ⟨ℓ, hℓL, hℓ⟩ := hmix A ρ hψ1
  -- maps `W → L` from `F` and right multiplication by `ℓ`
  obtain ⟨v, hv⟩ := hF 1
  let ψ : L →ₗ[R] A := ρ ∘ₗ ι ∘ₗ L.subtype
  let γs : Fin n → (W →ₗ[R] L) := fun i =>
    LinearMap.toSpanSingleton R L ⟨ℓ, hℓL⟩ ∘ₗ F ∘ₗ LinearMap.single R (fun _ => W) i
  have hsum : ∑ i, γs i (v i) = ⟨ℓ, hℓL⟩ := by
    have : ∑ i, γs i (v i) = F v • (⟨ℓ, hℓL⟩ : L) := by
      simp only [γs, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, ← Finset.sum_smul,
        ← map_sum]
      congr 2
      conv_rhs => rw [← Finset.univ_sum_single v]
      rfl
    rw [this, hv, one_smul]
  have hψ :
      ¬ IsEssential (LinearMap.ker (LinearMap.toSpanSingleton R A (ψ (∑ i, γs i (v i))))) := by
    rw [hsum]; exact hℓ
  obtain ⟨γ, k, hγk⟩ := exists_injective_comp_single_of_sum (fun k => V k) hVpm γs v ψ hψ
  let τ : V k →ₗ[R] L := γ ∘ₗ LinearMap.single R (fun k => V k) k
  by_cases hk : I k
  · let χ : Xb →ₗ[R] V k := LinearMap.codRestrict (V k) (LinearMap.inr R (N k) E ∘ₗ Xb.subtype)
      (fun x => hVin k hk _ (Submodule.mem_sup_right x.property))
    have hχ : Function.Injective χ := fun a b hab => by
      exact Subtype.ext (congrArg (fun p : V k => (p : N k × E).2) hab)
    let γX : X →ₗ[R] L := τ ∘ₗ χ ∘ₗ h.rangeRestrict
    have key : ∀ x, ψ (γX x) = 0 → h x = 0 := by
      intro x hx
      have h1 : χ (h.rangeRestrict x) = 0 :=
        hγk (by simp only [LinearMap.comp_apply, map_zero]; exact hx)
      have h2 : h.rangeRestrict x = 0 := hχ (by rw [h1, map_zero])
      exact congrArg Subtype.val h2
    have hγX0 : ∀ x, h x = 0 → γX x = 0 := by
      intro x hx
      have : h.rangeRestrict x = 0 := Subtype.ext hx
      simp only [γX, LinearMap.comp_apply, this, map_zero]
    refine ⟨γX, fun x hx => key x (by rw [hx, map_zero]), ?_⟩
    rw [disjoint_iff_inf_le]
    rintro e ⟨⟨x, rfl⟩, heB⟩
    have h0 := hρB _ heB
    have hx := key x h0
    rw [Submodule.mem_bot, LinearMap.comp_apply, LinearMap.comp_apply, hγX0 x hx, map_zero,
      map_zero]
  · exfalso
    apply hk
    let σ' : N k →ₗ[R] V k := LinearMap.codRestrict (V k) (LinearMap.inl R (N k) E)
      (fun n => hVout k hk n)
    have hσ' : Function.Injective σ' := fun a b hab => by
      exact congrArg (fun p : V k => (p : N k × E).1) hab
    refine ⟨A.subtype ∘ₗ ψ ∘ₗ τ ∘ₗ σ', ?_, ?_⟩
    · exact A.injective_subtype.comp (hγk.comp hσ')
    · rintro _ ⟨n, rfl⟩
      exact (ψ (τ (σ' n))).property

/-- The induction step for the embedding theorem (on the length of independent chains in `A`),
with target a left ideal `L` with `MixedFor ι L`. -/
theorem main (hfpf : P_79.{u}.left R) {t : ℕ} (N : Fin t → Type u) [∀ k, AddCommGroup (N k)]
    [∀ k, Module R (N k)] (hNpm : ∀ k, PairwiseMeet R (N k))
    (hNfin : ∀ k, Module.Finite R (N k)) (hNfaith : FaithfulSMul R ((k : Fin t) → N k))
    {ι : R →ₗ[R] E} (hι : Function.Injective ι) (hess : IsEssential (LinearMap.range ι))
    {L : Submodule R R} (hmix : MixedFor ι L) :
    ∀ (n : ℕ) (A B : Submodule R E), Module.Injective R A → ¬ HasIndepChain n A →
      Disjoint A B → ∀ (X : Type u) [AddCommGroup X] [Module R X], Module.Finite R X →
      ∀ h : X →ₗ[R] E, LinearMap.range h ≤ A →
      ∃ γ : X →ₗ[R] L, (∀ x, γ x = 0 → h x = 0) ∧
        Disjoint (LinearMap.range (ι ∘ₗ L.subtype ∘ₗ γ)) B := by
  have hιL : Function.Injective (ι ∘ₗ L.subtype) := hι.comp L.injective_subtype
  intro n
  induction n with
  | zero => intro A B _ hn; exact absurd trivial hn
  | succ n ih =>
      intro A B hA hn hAB X _ _ _ h hXA
      by_cases hA0 : A = ⊥
      · refine ⟨0, fun x _ => ?_, by simp⟩
        have := hXA (LinearMap.mem_range_self h x)
        rw [hA0, Submodule.mem_bot] at this
        exact this
      obtain ⟨U, hUA, hU⟩ := exists_isUniformSubmodule_le (n + 1) hn hA0
      obtain ⟨A₁, A₂, q₁, q₂, hA₁u, hA₁, hA₂, hd, hsup, hq₁, hq₂, hq⟩ := exists_split hA hUA hU
      have hn₂ : ¬ HasIndepChain n A₂ := fun hc => hn (by
        have := HasIndepChain.add hd (hasIndepChain_one_iff.mpr hA₁u.ne_bot) hc
        rwa [Nat.add_comm, hsup] at this)
      have hmem : ∀ x, h x ∈ A := fun x => hXA (LinearMap.mem_range_self h x)
      let h' : X →ₗ[R] A := LinearMap.codRestrict A h hmem
      have hd₁ : Disjoint A₁ (A₂ ⊔ B) :=
        Disjoint.disjoint_sup_right_of_disjoint_sup_left hd (by rw [hsup]; exact hAB)
      obtain ⟨γ₁, hγ₁, hγ₁B⟩ := base hfpf N hNpm hNfin hNfaith hι hess hmix hA₁ hA₁u hd₁
        (q₁ ∘ₗ h') (by rintro _ ⟨x, rfl⟩; exact hq₁ _)
      set S := LinearMap.range (ι ∘ₗ L.subtype ∘ₗ γ₁) with hS
      have hd₂ : Disjoint A₂ (S ⊔ B) := by
        have hA₂B : Disjoint A₂ B := hAB.mono_left (hsup ▸ le_sup_right)
        rw [sup_comm]
        exact Disjoint.disjoint_sup_right_of_disjoint_sup_left hA₂B hγ₁B.symm
      obtain ⟨γ₂, hγ₂, hγ₂B⟩ := ih A₂ (S ⊔ B) hA₂ hn₂ hd₂ X inferInstance (q₂ ∘ₗ h')
        (by rintro _ ⟨x, rfl⟩; exact hq₂ _)
      -- the two disjointness facts, elementwise
      have ha : ∀ x, (ι ∘ₗ L.subtype) (γ₂ x) ∈ S ⊔ B → γ₂ x = 0 := fun x hx => by
        have : (ι ∘ₗ L.subtype) (γ₂ x) ∈ LinearMap.range (ι ∘ₗ L.subtype ∘ₗ γ₂) ⊓ (S ⊔ B) :=
          ⟨⟨x, rfl⟩, hx⟩
        rw [hγ₂B.eq_bot, Submodule.mem_bot] at this
        exact hιL (by rw [this, map_zero])
      have hb : ∀ x, (ι ∘ₗ L.subtype) (γ₁ x) ∈ B → γ₁ x = 0 := fun x hx => by
        have : (ι ∘ₗ L.subtype) (γ₁ x) ∈ S ⊓ (A₂ ⊔ B) := ⟨⟨x, rfl⟩, Submodule.mem_sup_right hx⟩
        rw [hγ₁B.eq_bot, Submodule.mem_bot] at this
        exact hιL (by rw [this, map_zero])
      have hSx : ∀ x, (ι ∘ₗ L.subtype) (γ₁ x) ∈ S := fun x => ⟨x, rfl⟩
      refine ⟨γ₁ + γ₂, fun x hx => ?_, ?_⟩
      · have h2 : γ₂ x = 0 := ha x (by
          have : (ι ∘ₗ L.subtype) (γ₂ x) = -(ι ∘ₗ L.subtype) (γ₁ x) := by
            rw [eq_neg_iff_add_eq_zero, add_comm, ← map_add, ← LinearMap.add_apply, hx,
              map_zero]
          rw [this]
          exact Submodule.mem_sup_left (S.neg_mem (hSx x)))
        have h1 : γ₁ x = 0 := by
          have := hx; rwa [LinearMap.add_apply, h2, add_zero] at this
        have e1 : q₁ (h' x) = 0 := hγ₁ x h1
        have e2 : q₂ (h' x) = 0 := hγ₂ x h2
        have := hq (h' x)
        rw [e1, e2, add_zero] at this
        exact this.symm
      · rw [disjoint_iff_inf_le]
        rintro e ⟨⟨x, rfl⟩, heB⟩
        have h2 : γ₂ x = 0 := ha x (by
          have : (ι ∘ₗ L.subtype) (γ₂ x) =
              (ι ∘ₗ L.subtype) ((γ₁ + γ₂) x) - (ι ∘ₗ L.subtype) (γ₁ x) := by
            rw [LinearMap.add_apply, map_add, add_sub_cancel_left]
          rw [this]
          exact sub_mem (Submodule.mem_sup_right heB) (Submodule.mem_sup_left (hSx x)))
        have hB1 : (ι ∘ₗ L.subtype) (γ₁ x) ∈ B := by
          have := heB
          rwa [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.add_apply, h2, add_zero]
            at this
        rw [Submodule.mem_bot, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.add_apply,
          h2, add_zero, hb x hB1, map_zero, map_zero]

/-- Relative form.  `R` left FPF with (FD); `E` injective containing `R` essentially via `ι`.
Every `h : X → E` from a f.g. module whose range has no independent chain of length `n` factors
injectively through `R`: some `γ : X → R` has `ker γ ≤ ker h`. -/
theorem exists_ker_le (hfpf : P_79.{u}.left R) (hD : HasUniformFaithfulData R)
    (hE : Module.Injective R E) {ι : R →ₗ[R] E} (hι : Function.Injective ι)
    (hess : IsEssential (LinearMap.range ι)) {X : Type u} [AddCommGroup X] [Module R X]
    [Module.Finite R X] (h : X →ₗ[R] E) {n : ℕ}
    (hn : ¬ HasIndepChain n (LinearMap.range h)) :
    ∃ γ : X →ₗ[R] R, ∀ x, γ x = 0 → h x = 0 := by
  obtain ⟨t, N, _, _, hNpm, hNfin, hNfaith⟩ := hD
  obtain ⟨A, hXA, -, -, hAinj⟩ := exists_isCompl_isEssentialIn_of_injective hE (LinearMap.range h)
  obtain ⟨γ, hγ, -⟩ := main hfpf N hNpm hNfin hNfaith hι hess (mixedFor_top ι) n A ⊥ hAinj
    (fun hc => hn (hc.of_isEssentialIn hXA)) disjoint_bot_right X inferInstance h hXA.le
  exact ⟨Submodule.subtype ⊤ ∘ₗ γ, fun x hx => hγ x (Subtype.ext hx)⟩

/-- The embedding theorem (Faticoni 1988 Thm 2.6 when (FD) comes from `R`).  Over a left FPF ring
with (FD), every f.g. submodule of finite uniform dimension of an injective hull of `R` embeds
in `R`.  (`h : X ↪ E` is the submodule; `E` need only be injective with `ι(R)` essential.) -/
theorem deltaStar (hfpf : P_79.{u}.left R) (hD : HasUniformFaithfulData R)
    (hE : Module.Injective R E) {ι : R →ₗ[R] E} (hι : Function.Injective ι)
    (hess : IsEssential (LinearMap.range ι)) {X : Type u} [AddCommGroup X] [Module R X]
    [Module.Finite R X] (hX : HasFiniteUniformDimension R X) {h : X →ₗ[R] E}
    (hh : Function.Injective h) : ∃ γ : X →ₗ[R] R, Function.Injective γ := by
  obtain ⟨γ, hγ⟩ := exists_ker_le hfpf hD hE hι hess h (not_hasIndepChain_range hX hh)
  refine ⟨γ, ?_⟩
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  exact fun x hx => hh (by rw [hγ x hx, map_zero])

/-- Essential-extension form of the embedding theorem (no injective hull in the statement).  Over
a left FPF ring with (FD), every f.g. module `M` of finite uniform dimension containing `R`
essentially (via an injective `j : R → M`) embeds in `R`. -/
theorem exists_injective_of_isEssential (hfpf : P_79.{u}.left R) (hD : HasUniformFaithfulData R)
    {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hM : HasFiniteUniformDimension R M) {j : R →ₗ[R] M} (hj : Function.Injective j)
    (hjess : IsEssential (LinearMap.range j)) : ∃ θ : M →ₗ[R] R, Function.Injective θ := by
  obtain ⟨E, _, _, ι, hhull⟩ := exists_isInjectiveHull (R := R) R
  obtain ⟨h, hh⟩ := hhull.injective_module.out j hj ι
  have hinj : Function.Injective h := by
    rw [← LinearMap.ker_eq_bot]
    by_contra hne
    obtain ⟨_, ⟨⟨r, rfl⟩, hrk⟩, hr0⟩ := (Submodule.ne_bot_iff _).mp (hjess _ hne)
    have : r = 0 := hhull.injective_map (by rw [← hh r, map_zero]; exact hrk)
    exact hr0 (by rw [this, map_zero])
  exact deltaStar hfpf hD hhull.injective_module hhull.injective_map hhull.essential_range hM hinj

/-- **Faticoni 1988, Theorem 2.6** (essential-extension form, left-handed).  If `R` is left FPF
of finite left uniform dimension, every f.g. essential extension of `R` embeds in `R`. -/
theorem faticoni (hfpf : P_79.{u}.left R) (h85 : P_85.left R) {M : Type u} [AddCommGroup M]
    [Module R M] [Module.Finite R M] {j : R →ₗ[R] M} (hj : Function.Injective j)
    (hjess : IsEssential (LinearMap.range j)) : ∃ θ : M →ₗ[R] R, Function.Injective θ :=
  exists_injective_of_isEssential hfpf (hasUniformFaithfulData_of_P_85 h85)
    (hasFiniteUniformDimension_of_isEssential (M := R) h85 hj hjess) hj hjess

end DeltaStar

section Baer

variable {R : Type u} [Ring R]

open IdealHomExtension

/-- **The pushout of a map from a left ideal, modulo a complement.**  For `f : T → R`, the module
`M = (R² / {(t, -f t)}) / C` (`C` a complement of the copy of `R`) is f.g., contains `R`
essentially via `j`, and has an element `ξ` with `j (f t) = t • ξ`.  This replaces the injective
hull `E(R)` in Baer-criterion arguments. -/
theorem exists_pushout (T : Ideal R) (f : T →ₗ[R] R) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module R M) (j : R →ₗ[R] M) (ξ : M),
      Module.Finite R M ∧ Function.Injective j ∧ IsEssential (LinearMap.range j) ∧
        ∀ (t : R) (ht : t ∈ T), j (f ⟨t, ht⟩) = t • ξ := by
  classical
  let Γ : Submodule R (R × R) := LinearMap.range (LinearMap.prod T.subtype (-f))
  have hΓ : ∀ (t : R) (ht : t ∈ T), ((t, -f ⟨t, ht⟩) : R × R) ∈ Γ := fun t ht =>
    ⟨⟨t, ht⟩, rfl⟩
  let P := (R × R) ⧸ Γ
  let ι : R →ₗ[R] P := Γ.mkQ ∘ₗ LinearMap.inr R R R
  let ξ : P := Γ.mkQ ((1 : R), (0 : R))
  have hι : ∀ r : R, ι r = 0 → r = 0 := by
    intro r hr
    change Submodule.Quotient.mk ((0 : R), r) = 0 at hr
    obtain ⟨⟨t, ht⟩, hp⟩ := (Submodule.Quotient.mk_eq_zero Γ).mp hr
    have h1 := congrArg Prod.fst hp
    have h2 := congrArg Prod.snd hp
    simp only [LinearMap.prod_apply] at h1
    subst h1
    simp only [LinearMap.prod_apply] at h2
    have : f ⟨0, ht⟩ = 0 := by rw [show (⟨0, ht⟩ : T) = 0 from rfl, map_zero]
    rw [← h2]
    change -f ⟨0, ht⟩ = 0
    rw [this, neg_zero]
  have hιf : ∀ (t : R) (ht : t ∈ T), ι (f ⟨t, ht⟩) = t • ξ := by
    intro t ht
    change Submodule.Quotient.mk ((0 : R), f ⟨t, ht⟩) =
      t • Submodule.Quotient.mk ((1 : R), (0 : R))
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
    have := Γ.neg_mem (hΓ t ht)
    convert this using 1
    ext <;> simp
  obtain ⟨C, hC⟩ := exists_maximal_disjoint (LinearMap.range ι)
  let U := P ⧸ C
  let π : P →ₗ[R] U := C.mkQ
  let j : R →ₗ[R] U := π ∘ₗ ι
  have hj : ∀ r : R, j r = 0 → r = 0 := by
    intro r hr
    have hrC : ι r ∈ C := (Submodule.Quotient.mk_eq_zero C).mp hr
    have : ι r ∈ LinearMap.range ι ⊓ C := ⟨LinearMap.mem_range_self ι r, hrC⟩
    rw [hC.1.eq_bot, Submodule.mem_bot] at this
    exact hι r this
  have hess : ∀ z : U, z ≠ 0 → ∃ s : R, s • z ≠ 0 ∧ s • z ∈ LinearMap.range j := by
    intro z hz
    by_contra hcon
    push Not at hcon
    obtain ⟨p, rfl⟩ := C.mkQ_surjective z
    have hdisj : Disjoint (LinearMap.range ι) (C ⊔ Submodule.span R {p}) := by
      rw [disjoint_iff_inf_le]
      rintro x ⟨⟨r, rfl⟩, hx⟩
      obtain ⟨c, hc, y, hy, hcy⟩ := Submodule.mem_sup.mp hx
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hy
      have hπ : s • C.mkQ p = j r := by
        change s • C.mkQ p = C.mkQ (ι r)
        have hc0 : C.mkQ c = 0 := (Submodule.Quotient.mk_eq_zero C).mpr hc
        rw [← hcy, map_add, hc0, zero_add, map_smul]
      have h0 : j r = 0 := by
        rw [← hπ]
        by_contra hne
        exact hcon s hne ⟨r, hπ.symm⟩
      rw [hj r h0, map_zero]
      exact Submodule.zero_mem _
    have hle := hC.2 hdisj le_sup_left
    exact hz ((Submodule.Quotient.mk_eq_zero C).mpr
      (hle (Submodule.mem_sup_right (Submodule.mem_span_singleton_self p))))
  refine ⟨U, inferInstance, inferInstance, j, π ξ, ?_, ?_, isEssential_of_forall_exists_smul hess,
    fun t ht => ?_⟩
  · exact Module.Finite.of_surjective (π ∘ₗ Γ.mkQ) ((C.mkQ_surjective).comp Γ.mkQ_surjective)
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact hj
  · change π (ι (f ⟨t, ht⟩)) = t • π ξ
    rw [hιf, map_smul]

/-- **Baer's criterion via retractions.**  If every f.g. essential extension `j : R ↪ M` has a
retraction `θ : M → R` (`θ ∘ j = id`), then `R` is left self-injective. -/
theorem injective_of_forall_retraction
    (H : ∀ (M : Type u) [AddCommGroup M] [Module R M], Module.Finite R M →
      ∀ j : R →ₗ[R] M, Function.Injective j → IsEssential (LinearMap.range j) →
        ∃ θ : M →ₗ[R] R, ∀ r, θ (j r) = r) :
    Module.Injective R R := by
  refine Module.Baer.injective fun T f => ?_
  obtain ⟨M, _, _, j, ξ, hfin, hj, hess, hξ⟩ := exists_pushout T f
  obtain ⟨θ, hθ⟩ := H M hfin j hj hess
  refine ⟨LinearMap.toSpanSingleton R R (θ ξ), fun t ht => ?_⟩
  rw [LinearMap.toSpanSingleton_apply, ← map_smul, ← hξ t ht, hθ]

/-- An embedding `θ : M ↪ R` of an extension `j : R ↪ M` restricts to right multiplication by
`x = θ (j 1)` on `R`, and `x` has zero left annihilator. -/
theorem apply_eq_mul_of_injective {M : Type*} [AddCommGroup M] [Module R M] {j : R →ₗ[R] M}
    (hj : Function.Injective j) {θ : M →ₗ[R] R} (hθ : Function.Injective θ) :
    (∀ r, θ (j r) = r * θ (j 1)) ∧ ∀ y : R, y * θ (j 1) = 0 → y = 0 := by
  have h1 : ∀ r, θ (j r) = r * θ (j 1) := fun r => by
    rw [← smul_eq_mul, ← map_smul, ← map_smul, smul_eq_mul, mul_one]
  refine ⟨h1, fun y hy => ?_⟩
  have : j y = 0 := hθ (by rw [h1, hy, map_zero])
  exact hj (by rw [this, map_zero])

/-- Left FPF ∧ finite left uniform dimension ∧ left co-Hopfian ⟹ left self-injective.  Embed an essential extension `M ⊇ R` in `R`
(`faticoni`); `x = θ (j 1)` has zero left annihilator, hence is a unit, and `θ · x⁻¹` retracts. -/
theorem injective_of_P_83 (hfpf : P_79.{u}.left R) (h85 : P_85.left R) (h83 : P_83.left R) :
    Module.Injective R R := by
  refine injective_of_forall_retraction fun M _ _ _ j hj hess => ?_
  obtain ⟨θ, hθ⟩ := faticoni hfpf h85 hj hess
  obtain ⟨h1, hx⟩ := apply_eq_mul_of_injective hj hθ
  obtain ⟨u, hu⟩ := h83 _ hx
  refine ⟨LinearMap.toSpanSingleton R R (↑u⁻¹ : R) ∘ₗ θ, fun r => ?_⟩
  rw [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, h1, ← hu, smul_eq_mul, mul_assoc,
    Units.mul_inv, mul_one]

/-- Left FPF ∧ finite left uniform dimension ∧ left P-injective ⟹ left self-injective,
strengthening the co-Hopfian case.  As in `injective_of_P_83`, but `x = θ (j 1)`
with zero left annihilator only has a right inverse `x d = 1` (P-injectivity at `R x`), which
already makes `θ · d` a retraction. -/
theorem injective_of_P_95 (hfpf : P_79.{u}.left R) (h85 : P_85.left R) (h95 : P_95.left R) :
    Module.Injective R R := by
  refine injective_of_forall_retraction fun M _ _ _ j hj hess => ?_
  obtain ⟨θ, hθ⟩ := faticoni hfpf h85 hj hess
  obtain ⟨h1, hx⟩ := apply_eq_mul_of_injective hj hθ
  obtain ⟨d, hd⟩ := (P_95_iff R).mp h95 (θ (j 1)) 1 fun y hy => by rw [hx y hy, zero_mul]
  refine ⟨LinearMap.toSpanSingleton R R d ∘ₗ θ, fun r => ?_⟩
  rw [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, h1, smul_eq_mul, mul_assoc, ← hd,
    mul_one]

end Baer

/-- **Faticoni 1988, Cor. 2.10 for `X = R`** (left-handed).  Over a left FPF ring of finite left
uniform dimension, with `E` injective containing `R` essentially via `ι`, `R` embeds in every
left ideal `L` with mixed projections (`MixedFor ι L`). -/
theorem exists_injective_of_mixedFor {R E : Type u} [Ring R] [AddCommGroup E] [Module R E]
    (hfpf : P_79.{u}.left R) (h85 : P_85.left R)
    (hE : Module.Injective R E) {ι : R →ₗ[R] E} (hι : Function.Injective ι)
    (hess : IsEssential (LinearMap.range ι)) {L : Submodule R R} (hmix : MixedFor ι L) :
    ∃ γ : R →ₗ[R] L, Function.Injective γ := by
  obtain ⟨t, N, _, _, hNpm, hNfin, hNfaith⟩ := hasUniformFaithfulData_of_P_85 h85
  obtain ⟨A, hXA, -, -, hAinj⟩ := exists_isCompl_isEssentialIn_of_injective hE (LinearMap.range ι)
  obtain ⟨γ, hγ, -⟩ := main hfpf N hNpm hNfin hNfaith hι hess hmix ((udim R R).toNat + 1) A ⊥ hAinj
    (fun hc => not_hasIndepChain_range (M := R) h85 hι (hc.of_isEssentialIn hXA))
    disjoint_bot_right R inferInstance ι hXA.le
  refine ⟨γ, ?_⟩
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  exact fun x hx => hι (by rw [hγ x hx, map_zero])

end FPFDeltaStar

end DartLean
