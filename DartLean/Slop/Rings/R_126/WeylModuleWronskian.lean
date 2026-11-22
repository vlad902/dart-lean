module

public import DartLean.Slop.Rings.R_126.WeylModuleLattice
public import Mathlib.RingTheory.Polynomial.Wronskian

@[expose] public section

namespace DartLean

/-! # Kernels of operators on simple `A₁(ℚ)`-modules (Wronskian bound)

For a module `N` over `A₁(ℚ)` that is `ℚ[y]`-torsion-free and cyclic on `u`, killed by
`b = Σ_{j ≤ m} p_j(y) xʲ` (`p_m ≠ 0`, `m ≥ 1`), the solution space `K = {w : b w = 0}` is
finite-dimensional over `ℚ`, of dimension `≤ m²`:

* `ℚ`-independent solutions `wᵢ` give `ℚ[y]`-independent vectors `ωᵢ = (xʲ wᵢ)_{j<m}` (a relation
  `Σ fᵢ ωᵢ = 0` differentiates to `Σ fᵢ' ωᵢ = 0`; a relation of minimal support is then
  proportional to one with constant coefficients — `Polynomial.eq_C_mul_of_wronskian_eq_zero`);
* after multiplying by a power of the leading coefficient they lie in `L₀^m`, a `ℚ[y]`-module
  spanned by `m²` vectors.

Combined with `⋂ₖ (y - c)ᵏ N = 0` this gives `k` with `K ∩ (y - c)ᵏ N = 0`, hence
`R_126.WeylModule.exists_mul_injective`: `a, b ≠ 0` with `b u = 0` and `n ↦ b (a n)` injective. -/

open Polynomial

namespace Polynomial

/-- Over `ℚ`, a vanishing Wronskian `f g' - f' g = 0` with `f ≠ 0` forces `g = λ f`. -/
theorem eq_C_mul_of_wronskian_eq_zero {f g : ℚ[X]} (hf : f ≠ 0)
    (hw : f * derivative g - derivative f * g = 0) : ∃ c : ℚ, g = C c * f := by
  classical
  let := EuclideanDomain.gcdMonoid ℚ[X]
  set d := GCDMonoid.gcd g f with hd
  have hd0 : d ≠ 0 := gcd_ne_zero_of_right hf
  have hcop := isCoprime_div_gcd_div_gcd (p := g) hf
  set a := f / d with ha
  set b := g / d with hb
  have hfa : f = d * a := (EuclideanDomain.mul_div_cancel' hd0 (GCDMonoid.gcd_dvd_right g f)).symm
  have hgb : g = d * b := (EuclideanDomain.mul_div_cancel' hd0 (GCDMonoid.gcd_dvd_left g f)).symm
  have hw' : d ^ 2 * wronskian b a = 0 := by
    rw [wronskian]
    rw [hfa, hgb] at hw
    simp only [derivative_mul] at hw
    linear_combination (-1 : ℚ[X]) * hw
  have hw0 : wronskian b a = 0 := (mul_eq_zero.1 hw').resolve_left (pow_ne_zero 2 hd0)
  obtain ⟨hb', ha'⟩ := hcop.wronskian_eq_zero_iff.1 hw0
  have ha0 : a ≠ 0 := by rintro h; rw [h, mul_zero] at hfa; exact hf hfa
  rw [eq_C_of_derivative_eq_zero ha'] at hfa ha0
  rw [eq_C_of_derivative_eq_zero hb'] at hgb
  have hc0 : a.coeff 0 ≠ 0 := fun h => ha0 (by rw [h, map_zero])
  refine ⟨b.coeff 0 / a.coeff 0, ?_⟩
  rw [hgb, hfa, ← mul_assoc, mul_comm (C _) d, mul_assoc, ← map_mul, div_mul_cancel₀ _ hc0]

end Polynomial

namespace R_126.WeylModule

open R_66

variable {A N : Type*} [Ring A] [AddCommGroup N] [Module A N] {ψ : R_66 →+* A}

section Wronskian

variable [Module ℚ[X] N] (hX : ∀ (f : ℚ[X]) (n : N), f • n = ψ (Ymap f) • n)
  (m : ℕ) (p : ℕ → ℚ[X]) {ι : Type*} [Fintype ι] (w : ι → N)

/-- `Σᵢ fᵢ ωᵢ = 0` for `ωᵢ = (xʲ wᵢ)_{j<m}`. -/
def Rel (f : ι → ℚ[X]) : Prop :=
  ∀ j < m, ∑ i, f i • ψ (x ^ j) • w i = 0

theorem Rel.sub {f g : ι → ℚ[X]} (hf : Rel (ψ := ψ) m w f) (hg : Rel (ψ := ψ) m w g) :
    Rel (ψ := ψ) m w (f - g) := by
  intro j hj
  simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, hf j hj, hg j hj, sub_zero]

theorem Rel.smul {f : ι → ℚ[X]} (hf : Rel (ψ := ψ) m w f) (c : ℚ[X]) :
    Rel (ψ := ψ) m w (fun i => c * f i) := by
  intro j hj
  simp only [mul_smul, ← Finset.smul_sum, hf j hj, smul_zero]

include hX

theorem x_smul_poly_smul (f : ℚ[X]) (n : N) :
    ψ x • (f • n) = f • (ψ x • n) + derivative f • n := by
  rw [hX, hX, hX, ← mul_smul, ← mul_smul, ← map_mul, ← map_mul, x_mul_Ymap, map_add, add_smul]

/-- **Differentiating a relation.** -/
theorem Rel.derivative (htf : YTorsionFree ψ (N := N)) (hD : p m ≠ 0)
    (hw : ∀ i, ψ (∑ j ∈ Finset.range (m + 1), Ymap (p j) * x ^ j) • w i = 0)
    {f : ι → ℚ[X]} (hf : Rel (ψ := ψ) m w f) : Rel (ψ := ψ) m w (fun i => derivative (f i)) := by
  intro j hj
  have h := congrArg (fun z : N => ψ x • z) (hf j hj)
  simp only [Finset.smul_sum, smul_zero, x_smul_poly_smul hX] at h
  rw [Finset.sum_add_distrib] at h
  have hS : ∑ i, f i • ψ x • ψ (x ^ j) • w i = 0 := by
    have hpow : ∀ i, ψ x • ψ (x ^ j) • w i = ψ (x ^ (j + 1)) • w i := fun i => by
      rw [← mul_smul, ← map_mul, ← pow_succ']
    simp only [hpow]
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hj) with h' | h'
    · exact hf (j + 1) h'
    · -- `j + 1 = m`: multiply by the leading coefficient
      rw [show j + 1 = m from h']
      refine htf (p m) hD _ ?_
      rw [← hX, Finset.smul_sum]
      have htop : ∀ i, p m • ψ (x ^ m) • w i =
          -∑ j' ∈ Finset.range m, p j' • ψ (x ^ j') • w i := by
        intro i
        have := hw i
        rw [Finset.sum_range_succ, map_add, add_smul, add_eq_zero_iff_neg_eq] at this
        rw [hX, ← mul_smul, ← map_mul, ← this, map_sum, Finset.sum_smul]
        congr 1
        refine Finset.sum_congr rfl fun j' _ => ?_
        rw [hX, ← mul_smul, ← map_mul]
      simp only [smul_comm (p m) (f _), htop, smul_neg, Finset.smul_sum, Finset.sum_neg_distrib]
      rw [Finset.sum_comm, neg_eq_zero]
      refine Finset.sum_eq_zero fun j' hj' => ?_
      simp only [smul_comm (f _) (p j')]
      rw [← Finset.smul_sum, hf j' (Finset.mem_range.1 hj'), smul_zero]
  rw [hS, zero_add] at h
  exact h

/-- **Wronskian lemma.** `ℚ`-independent solutions of `b w = 0` admit no nontrivial
`ℚ[y]`-relation `Σ fᵢ ωᵢ = 0`. -/
theorem Rel.eq_zero [Module ℚ N] (hQ : ∀ (q : ℚ) (n : N), q • n = ψ (algebraMap ℚ R_66 q) • n)
    (htf : YTorsionFree ψ (N := N)) (hm : 0 < m) (hD : p m ≠ 0)
    (hw : ∀ i, ψ (∑ j ∈ Finset.range (m + 1), Ymap (p j) * x ^ j) • w i = 0)
    (hind : LinearIndependent ℚ w) {f : ι → ℚ[X]} (hf : Rel (ψ := ψ) m w f) : f = 0 := by
  classical
  suffices H : ∀ (n : ℕ) (f : ι → ℚ[X]), (Finset.univ.filter fun i => f i ≠ 0).card ≤ n →
      Rel (ψ := ψ) m w f → f = 0 from H _ f le_rfl hf
  intro n
  induction n with
  | zero =>
    intro f hcard _
    funext i
    by_contra hi
    have : i ∈ Finset.univ.filter fun i => f i ≠ 0 := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hcard)] at this
    exact absurd this (Finset.notMem_empty _)
  | succ n ih =>
    intro f hcard hf
    by_contra hne
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hne
    replace hi₀ : f i₀ ≠ 0 := hi₀
    set g : ι → ℚ[X] := fun i => f i₀ * Polynomial.derivative (f i) -
      Polynomial.derivative (f i₀) * f i with hg
    have hgrel : Rel (ψ := ψ) m w g :=
      Rel.sub m w (Rel.smul m w (Rel.derivative hX m p w htf hD hw hf) (f i₀))
        (Rel.smul m w hf (Polynomial.derivative (f i₀)))
    have hgsupp : (Finset.univ.filter fun i => g i ≠ 0) ⊆
        (Finset.univ.filter fun i => f i ≠ 0).erase i₀ := by
      intro i hi
      have hgi : g i ≠ 0 := (Finset.mem_filter.1 hi).2
      refine Finset.mem_erase.2 ⟨fun h => hgi (by rw [h, hg]; ring), ?_⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => hgi ?_⟩
      simp [hg, h]
    have hg0 : g = 0 := by
      refine ih g ?_ hgrel
      have h1 := Finset.card_le_card hgsupp
      rw [Finset.card_erase_of_mem (s := Finset.univ.filter fun i => f i ≠ 0) (a := i₀)
        (by simpa using hi₀)] at h1
      omega
    have hprop : ∀ i, ∃ c : ℚ, f i = C c * f i₀ := fun i =>
      Polynomial.eq_C_mul_of_wronskian_eq_zero hi₀ (congrFun hg0 i)
    choose c hc using hprop
    have h0 := hf 0 hm
    simp only [pow_zero, map_one, one_smul] at h0
    have hsum : f i₀ • ∑ i, c i • w i = 0 := by
      rw [Finset.smul_sum, ← h0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hc i, hQ, mul_comm, mul_smul, hX (C (c i)), Ymap_C]
    rw [hX] at hsum
    have hsum0 := htf _ hi₀ _ hsum
    have hci := Fintype.linearIndependent_iff.1 hind c hsum0 i₀
    have := hc i₀
    rw [hci, map_zero, zero_mul] at this
    exact hi₀ this

/-- **Dimension bound.** `ℚ`-independent solutions of `b w = 0` number at most `m²`. -/
theorem card_le_of_linearIndependent [Module ℚ N]
    (hQ : ∀ (q : ℚ) (n : N), q • n = ψ (algebraMap ℚ R_66 q) • n)
    (htf : YTorsionFree ψ (N := N)) (u : N) (hgen : ∀ w : N, ∃ s : R_66, w = ψ s • u)
    (hm : 0 < m) (hD : p m ≠ 0)
    (hbu : ψ (∑ j ∈ Finset.range (m + 1), Ymap (p j) * x ^ j) • u = 0) {k : ℕ} (w : Fin k → N)
    (hw : ∀ i, ψ (∑ j ∈ Finset.range (m + 1), Ymap (p j) * x ^ j) • w i = 0)
    (hind : LinearIndependent ℚ w) : k ≤ m * m := by
  classical
  have hex : ∀ ij : Fin k × Fin m, ∃ e, p m ^ e • ψ (x ^ (ij.2 : ℕ)) • w ij.1 ∈ L0 ψ u m := by
    intro ij
    obtain ⟨s, hs⟩ := hgen (ψ (x ^ (ij.2 : ℕ)) • w ij.1)
    obtain ⟨e, he⟩ := exists_pow_mul_mem_L0 hX u m p hbu s
    exact ⟨e, by rw [hs, hX, ← mul_smul, ← map_mul]; exact he⟩
  choose e he using hex
  set E := Finset.univ.sup e
  have hE : ∀ ij : Fin k × Fin m, p m ^ E • ψ (x ^ (ij.2 : ℕ)) • w ij.1 ∈ L0 ψ u m := by
    intro ij
    have hle : e ij ≤ E := Finset.le_sup (Finset.mem_univ _)
    rw [← Nat.sub_add_cancel hle, pow_add, mul_smul]
    exact Submodule.smul_mem _ _ (he ij)
  set ω : Fin k → (Fin m → N) := fun i j => p m ^ E • ψ (x ^ (j : ℕ)) • w i with hω
  have hli : LinearIndependent ℚ[X] ω := by
    rw [Fintype.linearIndependent_iff]
    intro f hf
    have hrel := Rel.eq_zero hX m p w hQ htf hm hD hw hind (f := fun i => f i * p m ^ E)
      (fun j hj => by
        have := congrFun hf ⟨j, hj⟩
        simpa [hω, Finset.sum_apply, mul_smul] using this)
    intro i
    exact (mul_eq_zero.1 (congrFun hrel i)).resolve_right (pow_ne_zero _ hD)
  set G : Fin m × Fin m → (Fin m → N) := fun jj => Pi.single jj.1 (ψ (x ^ (jj.2 : ℕ)) • u)
  have hsingle : ∀ (j : Fin m) (v : N), v ∈ L0 ψ u m →
      Pi.single j v ∈ Submodule.span ℚ[X] (Set.range G) := by
    intro j v hv
    induction hv using Submodule.span_induction with
    | mem z hz => obtain ⟨j', rfl⟩ := hz; exact Submodule.subset_span ⟨(j, j'), rfl⟩
    | zero => rw [Pi.single_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [Pi.single_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [Pi.single_smul']; exact Submodule.smul_mem _ c ha
  have hspan : Set.range ω ≤ Submodule.span ℚ[X] (Set.range G) := by
    rintro _ ⟨i, rfl⟩
    rw [← Finset.univ_sum_single (ω i)]
    exact Submodule.sum_mem _ fun j _ => hsingle j _ (hE (i, j))
  have hcard := linearIndependent_le_span' ω hli (Set.range G) hspan
  rw [Cardinal.mk_fintype, Fintype.card_fin, Nat.cast_le] at hcard
  calc k ≤ Fintype.card (Set.range G) := hcard
    _ ≤ Fintype.card (Fin m × Fin m) := Fintype.card_range_le G
    _ = m * m := by simp

end Wronskian

/-- Torsion-free case of `exists_mul_injective`. If `N` is `ℚ[y]`-torsion-free and cyclic on `u ≠
0`, and `b ≠ 0` kills `u`, there is `a ≠ 0` with `n ↦ b (a n)` injective: `a = (y - c)ᵏ` with `ker b
∩ (y - c)ᵏ N = 0`, which exists because `ker b` is finite-dimensional and `⋂ₖ (y - c)ᵏ N = 0`. -/
theorem exists_mul_injective_of_tf (htf : YTorsionFree ψ (N := N)) (u : N) (hu : u ≠ 0)
    (hgen : ∀ w : N, ∃ s : R_66, w = ψ s • u) {b : R_66} (hb : b ≠ 0) (hbu : ψ b • u = 0) :
    ∃ a : R_66, a ≠ 0 ∧ ∀ n : N, ψ b • ψ a • n = 0 → n = 0 := by
  let := polyModule ψ (N := N)
  let := ratModule ψ (N := N)
  have hX : ∀ (f : ℚ[X]) (n : N), f • n = ψ (Ymap f) • n := fun _ _ => rfl
  have hQ : ∀ (q : ℚ) (n : N), q • n = ψ (algebraMap ℚ R_66 q) • n := fun _ _ => rfl
  obtain ⟨c, hc⟩ := exists_iInf_eq_bot ψ htf u hgen hb hbu
  obtain ⟨m, p, hD, rfl⟩ := exists_normalForm hb
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      simp only [zero_add, Finset.sum_range_one, pow_zero, mul_one] at hbu
      exact absurd (htf _ hD _ hbu) hu
    · exact h0
  set B := ∑ j ∈ Finset.range (m + 1), Ymap (p j) * x ^ j
  have hcomm : ∀ (s : R_66) (q : ℚ) (n : N), ψ s • q • n = q • ψ s • n := by
    intro s q n
    rw [hQ, hQ, ← mul_smul, ← mul_smul, ← map_mul, ← map_mul, Algebra.commutes]
  let K : Submodule ℚ N :=
    { carrier := {w | ψ B • w = 0}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [smul_add, ha, hb, add_zero]
      zero_mem' := by simp
      smul_mem' := fun q w hw => by
        simp only [Set.mem_ofPred_eq] at hw ⊢
        rw [hcomm, hw, smul_zero] }
  have hKfin : FiniteDimensional ℚ K := by
    refine Module.rank_lt_aleph0_iff.1 (lt_of_le_of_lt (rank_le (n := m * m) ?_)
      Cardinal.natCast_lt_aleph0)
    intro s hs
    let w : Fin s.card → N := fun i => ((s.equivFin.symm i : s) : K)
    have hwli : LinearIndependent ℚ w :=
      (hs.comp _ s.equivFin.symm.injective).map' K.subtype (Submodule.ker_subtype K)
    exact card_le_of_linearIndependent hX m p hQ htf u hgen hm hD hbu w
      (fun i => ((s.equivFin.symm i : s) : K).property) hwli
  set Y : ℕ → R_66 := fun k => Ymap ((X - C c) ^ k) with hY
  have hYmul : ∀ k k' : ℕ, k ≤ k' → ∀ n : N, ψ (Y k') • n = ψ (Y k) • ψ (Y (k' - k)) • n := by
    intro k k' hk n
    rw [← mul_smul, ← map_mul, hY, ← map_mul, ← pow_add, Nat.add_sub_cancel' hk]
  let Rg : ℕ → Submodule ℚ N := fun k =>
    { carrier := {w | ∃ z, w = ψ (Y k) • z}
      add_mem' := fun {a b} ha hb => by
        obtain ⟨z, rfl⟩ := ha
        obtain ⟨z', rfl⟩ := hb
        exact ⟨z + z', by rw [smul_add]⟩
      zero_mem' := ⟨0, by rw [smul_zero]⟩
      smul_mem' := fun q w hw => by
        obtain ⟨z, rfl⟩ := hw
        exact ⟨q • z, by rw [hcomm]⟩ }
  have hRanti : ∀ k k' : ℕ, k ≤ k' → Rg k' ≤ Rg k := by
    rintro k k' hk _ ⟨z, rfl⟩
    exact ⟨ψ (Y (k' - k)) • z, hYmul k k' hk z⟩
  let F : ℕ →o (Submodule ℚ K)ᵒᵈ :=
    ⟨fun k => OrderDual.toDual ((Rg k).comap K.subtype), fun k k' hk =>
      Submodule.comap_mono (hRanti k k' hk)⟩
  obtain ⟨n₀, hn₀⟩ := IsArtinian.monotone_stabilizes F
  refine ⟨Y n₀, Ymap_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero c)), fun n hn => ?_⟩
  have hAn : ψ (Y n₀) • n ∈ K := hn
  have hmem : ∀ k, ψ (Y n₀) • n ∈ Rg k := by
    intro k
    rcases le_total n₀ k with h | h
    · have h1 : (⟨_, hAn⟩ : K) ∈ (Rg n₀).comap K.subtype := ⟨n, rfl⟩
      have h2 : (Rg n₀).comap K.subtype = (Rg k).comap K.subtype :=
        congrArg OrderDual.ofDual (hn₀ k h)
      rw [h2] at h1
      exact h1
    · exact hRanti k n₀ h ⟨n, rfl⟩
  have hzero : ψ (Y n₀) • n = 0 := hc _ fun k => by
    obtain ⟨z, hz⟩ := hmem k
    exact ⟨z, hz⟩
  exact htf _ (pow_ne_zero _ (X_sub_C_ne_zero c)) n hzero

variable (ψ) in
/-- In a module over `A₁(ℚ)` in which every nonzero element generates, every
`u ≠ 0` is killed by some `b ≠ 0` for which there is `a ≠ 0` with `n ↦ b (a n)` injective. -/
theorem exists_mul_injective
    (hgen : ∀ u : N, u ≠ 0 → ∀ w : N, ∃ s : R_66, w = ψ s • u) (u : N) (hu : u ≠ 0) :
    ∃ a b : R_66, a ≠ 0 ∧ b ≠ 0 ∧ ψ b • u = 0 ∧ ∀ n : N, ψ b • ψ a • n = 0 → n = 0 := by
  rcases yTorsionFree_or_forall ψ hgen with htf | hy
  · obtain ⟨b, hb, hbu⟩ := exists_ne_zero_smul_eq_zero ψ hgen u
    obtain ⟨a, ha, hinj⟩ := exists_mul_injective_of_tf htf u hu (hgen u hu) hb hbu
    exact ⟨a, b, ha, hb, hbu, hinj⟩
  set ψ' := ψ.comp fourier.toRingHom
  rcases yTorsionFree_or_forall ψ' (hgen_fourier ψ hgen) with htf | hy'
  · obtain ⟨b, hb, hbu⟩ := exists_ne_zero_smul_eq_zero ψ' (hgen_fourier ψ hgen) u
    obtain ⟨a, ha, hinj⟩ :=
      exists_mul_injective_of_tf htf u hu (hgen_fourier ψ hgen u hu) hb hbu
    exact ⟨fourier a, fourier b, (map_ne_zero_iff _ fourier_injective).2 ha,
      (map_ne_zero_iff _ fourier_injective).2 hb, hbu, hinj⟩
  · obtain ⟨q, hq, hqu⟩ := hy' u
    let := ratModule ψ (N := N)
    refine (false_of_torsion (fun _ _ => rfl) u hu (hgen u hu) hy hq ?_).elim
    rw [← fourier_Ymap]
    exact hqu

end R_126.WeylModule

end DartLean
