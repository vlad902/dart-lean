module

public import DartLean.Slop.Dimension.BadRelationFlatDimension

@[expose] public section

/-! # Local rings with nilpotent maximal ideal have weak global dimension `0` or `∞`

Let `(R, 𝔪)` be a commutative local ring with `𝔪` nilpotent and `𝔪 ≠ 0`.  Then
`w.gl.dim R = ∞` (hence `gl.dim R = ∞`).  This is the commutative case of the classical fact that
a perfect ring which is not semisimple has infinite (weak) global dimension.

Proof (minimal free covers).  Pick `s ≠ 0` with `𝔪 s = 0` (from the last nonzero power of `𝔪`),
so `ann s = 𝔪`.  Call a module `N` *good* if `N ≠ 0` and `s N = 0`.

* A good `N` has the bad relation `s • n = 0`, `n ∉ 𝔪 N = (ann s) N`, because `𝔪 N ≠ N` by
  Nakayama for the nilpotent ideal `𝔪`.
* Lift a basis of the `R/𝔪`-vector space `N/𝔪N` to `N`; by nilpotent Nakayama the lifts generate
  `N`, giving a free cover `F = R^{(ι)} ↠ N` whose kernel `K` has all coefficients in `𝔪`
  (linear independence mod `𝔪`), so `s K = 0`; and `K ≠ 0` because `s • eᵢ ∈ K`.

So `K` is again good, and `BadRelation.BadChain` gives `w.gl.dim R = ∞` starting from `R/𝔪`. -/

namespace DartLean

namespace NilpotentLocal

open IsLocalRing BadRelation CategoryTheory

universe u

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- **Nakayama for a nilpotent ideal**, no finiteness needed: `L + 𝔪 N = N` forces `L = N`. -/
theorem eq_top_of_sup_smul_top {k : ℕ} (hk : maximalIdeal R ^ k = ⊥) {N : Type*}
    [AddCommGroup N] [Module R N] (L : Submodule R N)
    (h : L ⊔ maximalIdeal R • (⊤ : Submodule R N) = ⊤) : L = ⊤ := by
  have key : ∀ j : ℕ, L ⊔ maximalIdeal R ^ j • (⊤ : Submodule R N) = ⊤ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      refine top_le_iff.mp ?_
      calc (⊤ : Submodule R N) = L ⊔ maximalIdeal R ^ j • (⊤ : Submodule R N) := ih.symm
        _ = L ⊔ maximalIdeal R ^ j • (L ⊔ maximalIdeal R • (⊤ : Submodule R N)) := by rw [h]
        _ = L ⊔ (maximalIdeal R ^ j • L ⊔ maximalIdeal R ^ (j + 1) • (⊤ : Submodule R N)) := by
          rw [Submodule.smul_sup, pow_succ, Submodule.mul_smul]
        _ ≤ L ⊔ maximalIdeal R ^ (j + 1) • (⊤ : Submodule R N) :=
          sup_le le_sup_left (sup_le (Submodule.smul_le_right.trans le_sup_left) le_sup_right)
  have := key k
  rwa [hk, Submodule.bot_smul, sup_bot_eq] at this

theorem exists_notMem_smul_top {k : ℕ} (hk : maximalIdeal R ^ k = ⊥) {N : Type*}
    [AddCommGroup N] [Module R N] [Nontrivial N] :
    ∃ n : N, n ∉ maximalIdeal R • (⊤ : Submodule R N) := by
  by_contra! h
  have htop : maximalIdeal R • (⊤ : Submodule R N) = ⊤ := eq_top_iff.mpr fun n _ => h n
  have := eq_top_of_sup_smul_top hk ⊥ (by rw [htop, sup_top_eq])
  exact bot_ne_top this

variable {s : R} (hs0 : s ≠ 0) (hsM : ∀ m ∈ maximalIdeal R, m * s = 0)
include hs0 hsM

theorem ann_eq : ann s = maximalIdeal R := by
  ext r
  rw [mem_ann]
  refine ⟨fun h => ?_, hsM r⟩
  by_contra hr
  have hu : IsUnit r := by simpa [mem_maximalIdeal, mem_nonunits_iff] using hr
  exact hs0 (by simpa [hu.mul_right_eq_zero] using h)

/-- The "good" modules: nonzero and killed by `s`. -/
def Good (s : R) (N : ModuleCat.{u} R) : Prop := Nontrivial N ∧ ∀ n : N, s • n = 0

theorem Good.bad {k : ℕ} (hk : maximalIdeal R ^ k = ⊥) {N : ModuleCat.{u} R} (h : Good s N) :
    HasBadRelation R N := by
  have := h.1
  obtain ⟨n, hn⟩ := exists_notMem_smul_top hk (N := N)
  exact ⟨s, n, h.2 n, by rwa [ann_eq hs0 hsM]⟩

theorem Good.step {k : ℕ} (hk : maximalIdeal R ^ k = ⊥) {N : ModuleCat.{u} R} (h : Good s N) :
    ∃ (K F : ModuleCat.{u} R) (_ : Module.Flat R F) (i : K →ₗ[R] F) (p : F →ₗ[R] N),
      Function.Injective i ∧ Function.Exact i p ∧ Function.Surjective p ∧ Good s K := by
  classical
  have hNt := h.1
  let 𝔪 := maximalIdeal R
  let _ : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  let V := N ⧸ 𝔪 • (⊤ : Submodule R N)
  let b := Module.Basis.ofVectorSpace (R ⧸ 𝔪) V
  let ι := Module.Basis.ofVectorSpaceIndex (R ⧸ 𝔪) V
  have hlift : ∀ i : ι, ∃ n : N, Submodule.Quotient.mk n = b i := fun i =>
    Submodule.Quotient.mk_surjective _ (b i)
  let lift : ι → N := fun i => (hlift i).choose
  have hlift_spec : ∀ i, Submodule.Quotient.mk (p := 𝔪 • (⊤ : Submodule R N)) (lift i) = b i :=
    fun i => (hlift i).choose_spec
  let p : (ι →₀ R) →ₗ[R] N := Finsupp.linearCombination R lift
  -- the image of `p f` in `V` is the `b`-combination of the residues of `f`
  have hkey : ∀ f : ι →₀ R, Submodule.Quotient.mk (p := 𝔪 • (⊤ : Submodule R N)) (p f) =
      Finsupp.linearCombination (R ⧸ 𝔪) b (f.mapRange (Ideal.Quotient.mk 𝔪) (map_zero _)) := by
    intro f
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      rw [map_add, Submodule.Quotient.mk_add, hf, hg, ← map_add]
      congr 1
      exact (Finsupp.mapRange_add (map_add _) f g).symm
    | single i r =>
      rw [Finsupp.mapRange_single, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single, ← hlift_spec, Module.Quotient.mk_smul_mk]
  -- surjectivity: the lifts generate `N` modulo `𝔪 N`, hence generate `N`
  have hsurj : Function.Surjective p := by
    rw [← LinearMap.range_eq_top]
    refine eq_top_of_sup_smul_top hk _ (eq_top_iff.mpr fun n _ => ?_)
    have hmem : ∀ v : V, ∃ l ∈ LinearMap.range p,
        Submodule.Quotient.mk (p := 𝔪 • (⊤ : Submodule R N)) l = v := by
      intro v
      have hv : v ∈ Submodule.span (R ⧸ 𝔪) (Set.range b) := by rw [b.span_eq]; trivial
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        exact ⟨lift i, ⟨Finsupp.single i 1, by simp [p]⟩, hlift_spec i⟩
      | zero => exact ⟨0, zero_mem _, by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨l, hl, rfl⟩ := hx
        obtain ⟨l', hl', rfl⟩ := hy
        exact ⟨l + l', add_mem hl hl', by simp⟩
      | smul c x _ hx =>
        obtain ⟨l, hl, rfl⟩ := hx
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
        exact ⟨r • l, Submodule.smul_mem _ r hl, (Module.Quotient.mk_smul_mk _ _ _ _).symm⟩
    obtain ⟨l, hl, hln⟩ := hmem (Submodule.Quotient.mk n)
    rw [Submodule.Quotient.eq] at hln
    have : n = l - (l - n) := by abel
    rw [this]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left hl) (Submodule.mem_sup_right hln)
  -- the kernel is killed by `s`
  have hker : ∀ f ∈ LinearMap.ker p, s • f = 0 := by
    intro f hf
    have h0 : Finsupp.linearCombination (R ⧸ 𝔪) b
        (f.mapRange (Ideal.Quotient.mk 𝔪) (map_zero _)) = 0 := by
      rw [← hkey, LinearMap.mem_ker.mp hf, Submodule.Quotient.mk_zero]
    have hz := linearIndependent_iff.mp b.linearIndependent _ h0
    ext i
    have hi := congrArg (fun g => g i) hz
    simp only [Finsupp.mapRange_apply, Finsupp.coe_zero, Pi.zero_apply,
      Ideal.Quotient.eq_zero_iff_mem] at hi
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply]
    rw [mul_comm]
    exact hsM _ hi
  -- the index set is nonempty, and `s • eᵢ` is a nonzero element of the kernel
  have hVnt : Nontrivial V := by
    obtain ⟨n, hn⟩ := exists_notMem_smul_top hk (N := N)
    refine ⟨⟨Submodule.Quotient.mk n, 0, fun he => hn ?_⟩⟩
    rwa [Submodule.Quotient.mk_eq_zero] at he
  obtain ⟨i⟩ := b.index_nonempty
  have hsi : s • Finsupp.single i (1 : R) ∈ LinearMap.ker p := by
    rw [LinearMap.mem_ker, map_smul]
    exact h.2 _
  refine ⟨ModuleCat.of R (LinearMap.ker p), ModuleCat.of R (ι →₀ R), inferInstance,
    (LinearMap.ker p).subtype, p, Subtype.val_injective, ?_, hsurj, ?_, ?_⟩
  · exact LinearMap.exact_subtype_ker_map p
  · refine ⟨⟨⟨_, hsi⟩, 0, fun he => hs0 ?_⟩⟩
    have := congrArg (fun g : ι →₀ R => g i) (congrArg Subtype.val he)
    simpa using this
  · rintro ⟨f, hf⟩
    exact Subtype.ext (hker f hf)

/-- **A local ring with nilpotent maximal ideal and a nonzero socle element in `𝔪` has infinite
weak global dimension.** -/
theorem weakGlobalDim_eq_top_of_socle {k : ℕ} (hk : maximalIdeal R ^ k = ⊥)
    (hsm : s ∈ maximalIdeal R) : weakGlobalDim R = ⊤ := by
  have hP : BadChain R R (Good s) :=
    ⟨fun x ↦ ⟨x, 1, by simp, by simp⟩, fun _ h ↦ h.bad hs0 hsM hk,
      fun _ h ↦ h.step hs0 hsM hk⟩
  refine hP.weakGlobalDim_eq_top (M := ModuleCat.of R (R ⧸ maximalIdeal R)) ⟨inferInstance, ?_⟩
  intro x
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk _ (s * r) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_right _ _ hsm

omit hs0 hsM in
/-- **A commutative local ring whose maximal ideal is nilpotent and nonzero has weak global
dimension `∞`.** -/
theorem weakGlobalDim_eq_top {k : ℕ} (hk : maximalIdeal R ^ k = ⊥)
    (hne : maximalIdeal R ≠ ⊥) : weakGlobalDim R = ⊤ := by
  classical
  have hex : ∃ k, maximalIdeal R ^ k = ⊥ := ⟨k, hk⟩
  let k₀ := Nat.find hex
  have hk₀ : maximalIdeal R ^ k₀ = ⊥ := Nat.find_spec hex
  have hk₀0 : k₀ ≠ 0 := fun h0 => by
    rw [h0, pow_zero, Ideal.one_eq_top] at hk₀
    exact top_ne_bot hk₀
  have hk₀1 : k₀ ≠ 1 := fun h1 => by
    rw [h1, pow_one] at hk₀
    exact hne hk₀
  have hprev : maximalIdeal R ^ (k₀ - 1) ≠ ⊥ := Nat.find_min hex (by omega)
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hprev
  have hsm : s ∈ maximalIdeal R := Ideal.pow_le_self (by omega) hs
  refine weakGlobalDim_eq_top_of_socle hs0 (fun m hm => ?_) hk₀ hsm
  have : m * s ∈ maximalIdeal R ^ k₀ := by
    have e : k₀ = (k₀ - 1) + 1 := by omega
    rw [e, pow_succ']
    exact Ideal.mul_mem_mul hm hs
  rwa [hk₀, Ideal.mem_bot] at this

end NilpotentLocal

end DartLean
