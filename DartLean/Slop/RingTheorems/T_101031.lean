module

public import DartLean.Slop.RingTheorems.T_100443
public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.RingProperties.P_85.Def
public import DartLean.Slop.RingProperties.P_89.Def
public import Mathlib.Data.Nat.Nth
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.Tactic.ENatToNat

@[expose] public section

universe u

namespace DartLean

namespace FPFSemiperfectFud

variable {R : Type u} [Ring R]

/-- Elements of the left submodule of `ι → R` spanned by the `Pi.single i (1 - f)` have every
coordinate killed by `f` on the right. -/
theorem coord_mul_eq_zero {ι : Type} [DecidableEq ι] {f : R} (hf : IsIdempotentElem f)
    {z : ι → R} (hz : z ∈ Submodule.span R (Set.range fun i => Pi.single i (1 - f)))
    (i : ι) : z i * f = 0 := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    by_cases hij : i = j
    · subst hij; simp [sub_mul, hf.eq]
    · simp [hij]
  | zero => simp
  | add x y _ _ hx hy => simp [add_mul, hx, hy]
  | smul c x _ hx => simp [mul_assoc, hx]

/-- **Trace lemma.** Let `R` be left FPF, `f`, `F` idempotents with
`l(RfR) ∩ l(R(1-F)R) = 0`, and `a : ι → R` with `aᵢ f = aᵢ` and `l(aᵢ : i ≠ i₀) ⊆ l(a_{i₀})`.
The FPF test on `X = (Rf)^ι / R a ⊕ R / RF` (written as `(ι → R) / (R a + ∑ R (1-f) eᵢ)`)
writes `1 = ∑ₖ (∑ᵢ uₖᵢ gₖᵢ + yₖ hₖ)` with `gₖᵢ ∈ fR`, `∑ᵢ aᵢ gₖᵢ = 0` and `F hₖ = 0`. -/
theorem exists_trace_decomp (hfpf : P_79.left R) {ι : Type} [Fintype ι] (i₀ : ι)
    {f F : R} (hf : IsIdempotentElem f) (hFi : IsIdempotentElem F) (a : ι → R)
    (haf : ∀ i, a i * f = a i)
    (hlast : ∀ s, (∀ i, i ≠ i₀ → s * a i = 0) → s * a i₀ = 0)
    (hF : ∀ r, (∀ x, r * x * f = 0) → (∀ x, r * x * (1 - F) = 0) → r = 0) :
    ∃ (n : ℕ) (u g : Fin n → ι → R) (y h : Fin n → R), (∀ k i, (1 - f) * g k i = 0) ∧
      (∀ k, ∑ i, a i * g k i = 0) ∧ (∀ k, F * h k = 0) ∧
      ∑ k, (∑ i, u k i * g k i + y k * h k) = 1 := by
  classical
  let K₀ : Submodule R (ι → R) := Submodule.span R (Set.range fun i => Pi.single i (1 - f))
  let K : Submodule R (ι → R) := Submodule.span R {a} ⊔ K₀
  let L : Submodule R R := Submodule.span R {F}
  have hfa : FaithfulSMul R (((ι → R) ⧸ K) × (R ⧸ L)) := by
    refine ⟨fun {r₁ r₂} h => sub_eq_zero.mp (hF _ (fun x => ?_) (fun x => ?_))⟩
    · have hm := h (Submodule.Quotient.mk (Pi.single i₀ (x * f)), 0)
      rw [← sub_eq_zero, ← sub_smul] at hm
      have hm1 : (r₁ - r₂) • Pi.single i₀ (x * f) ∈ K :=
        (Submodule.Quotient.mk_eq_zero K).mp (by
          simpa [Submodule.Quotient.mk_smul] using congrArg Prod.fst hm)
      obtain ⟨p, hp, z, hz, hpz⟩ := Submodule.mem_sup.mp hm1
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hp
      have hcoord : ∀ i, ((r₁ - r₂) • Pi.single i₀ (x * f) : ι → R) i * f = s * a i := by
        intro i
        rw [← hpz, Pi.add_apply, add_mul, coord_mul_eq_zero hf hz i, add_zero, Pi.smul_apply,
          smul_eq_mul, mul_assoc, haf]
      have hs : s * a i₀ = 0 := hlast s fun i hi => by
        rw [← hcoord i]; simp [hi]
      have := hcoord i₀
      simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, hs] at this
      rw [mul_assoc, mul_assoc, hf.eq, ← mul_assoc] at this
      exact this
    · have hm := h (0, Submodule.Quotient.mk x)
      rw [← sub_eq_zero, ← sub_smul] at hm
      have hm2 : (r₁ - r₂) * x ∈ L :=
        (Submodule.Quotient.mk_eq_zero L).mp (by
          rw [← smul_eq_mul, Submodule.Quotient.mk_smul]
          simpa using congrArg Prod.snd hm)
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm2
      rw [← hc, smul_eq_mul, mul_assoc, mul_sub, mul_one, hFi.eq, sub_self, mul_zero]
  obtain ⟨n, φ, hφ⟩ := hfpf (((ι → R) ⧸ K) × (R ⧸ L)) inferInstance hfa
  obtain ⟨w, hw⟩ := hφ 1
  let ψ : Fin n → (((ι → R) ⧸ K) × (R ⧸ L)) →ₗ[R] R := fun k =>
    φ ∘ₗ LinearMap.single R (fun _ => (((ι → R) ⧸ K) × (R ⧸ L))) k
  let θ : Fin n → (ι → R) →ₗ[R] R := fun k => ψ k ∘ₗ LinearMap.inl R _ _ ∘ₗ K.mkQ
  let χ : Fin n → R →ₗ[R] R := fun k => ψ k ∘ₗ LinearMap.inr R _ _ ∘ₗ L.mkQ
  choose u hu using fun k => Submodule.Quotient.mk_surjective K (w k).1
  choose y hy using fun k => Submodule.Quotient.mk_surjective L (w k).2
  have hsingle : ∀ i : ι, (fun j => if i = j then (1 : R) else 0) = Pi.single i 1 := fun i => by
    ext j; simp [Pi.single_apply, eq_comm]
  have hθK : ∀ k, ∀ z ∈ K, θ k z = 0 := fun k z hz => by
    simp [θ, (Submodule.Quotient.mk_eq_zero K).mpr hz, Prod.mk_zero_zero]
  refine ⟨n, u, fun k i => θ k (Pi.single i 1), y, fun k => χ k 1, fun k i => ?_, fun k => ?_,
    fun k => ?_, ?_⟩
  · rw [← smul_eq_mul, ← map_smul, show (1 - f) • (Pi.single i 1 : ι → R) = Pi.single i (1 - f)
      by ext j; simp [Pi.single_apply]]
    exact hθK k _ (Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩))
  · have := LinearMap.pi_apply_eq_sum_univ (θ k) a
    rw [hθK k a (Submodule.mem_sup_left (Submodule.mem_span_singleton_self a))] at this
    rw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, hsingle]
  · rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    simp [χ, (Submodule.Quotient.mk_eq_zero L).mpr (Submodule.mem_span_singleton_self F),
      Prod.mk_zero_zero]
  · have hsplit : ∀ k, ψ k (w k) = θ k (u k) + χ k (y k) := fun k => by
      have : w k = (Submodule.Quotient.mk (u k), 0) + (0, Submodule.Quotient.mk (y k)) := by
        ext <;> simp [hu, hy]
      rw [this, map_add]
      rfl
    have hφw : φ w = ∑ k, ψ k (w k) := by
      conv_lhs => rw [← Finset.univ_sum_single w]
      rw [map_sum]
      rfl
    refine Eq.trans ?_ hw
    rw [hφw]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hsplit, LinearMap.pi_apply_eq_sum_univ (θ k) (u k)]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_eq_mul, hsingle]
    · rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

/-- **Class step.** For local idempotents `f`, `e` with `e ∉ {β f α}`, every
`f x e y f` lies in `J`: otherwise it is invertible in `fRf`, giving `α ∈ fRe`, `β ∈ eRf` with
`α β = f`; then `β α` is an idempotent of the local corner `eRe`, nonzero since `f ≠ 0`, so
`β α = e = β f α`. -/
theorem mul_mem_jacobson_of_not_class {f e : R} (hf : IsLocalIdempotent f)
    (he : IsLocalIdempotent e) (hne : ¬ ∃ α β : R, e = β * f * α) (x y : R) :
    f * x * e * y * f ∈ Ring.jacobson R := by
  have hfi := hf.isIdempotentElem.eq
  have hei := he.isIdempotentElem.eq
  set c := f * x * e * y * f with hc
  rcases hf.mem_jacobson_or_isUnit c (by simp only [hc, ← mul_assoc, hfi])
      (by simp only [hc, mul_assoc, hfi]) with h | ⟨v, -, -, -, hvc⟩
  · exact h
  exfalso
  set α := v * f * x * e
  set β := e * y * f
  have hαβ : α * β = f := by
    rw [← hvc, hc]; simp only [α, β, mul_assoc]; rw [← mul_assoc e e, hei]
  have hβf : β * f = β := by simp only [β, mul_assoc, hfi]
  have hαe : α * e = α := by simp only [α, mul_assoc, hei]
  have hidem : IsIdempotentElem (β * α) := by
    unfold IsIdempotentElem
    calc β * α * (β * α) = β * (α * β) * α := by simp only [mul_assoc]
      _ = β * α := by rw [hαβ, hβf]
  have heba : e * (β * α) = β * α := by simp only [β, ← mul_assoc, hei]
  have hbae : β * α * e = β * α := by rw [mul_assoc, hαe]
  rcases he.mem_jacobson_or_isUnit (β * α) heba hbae with hJ | ⟨w, -, -, hw, -⟩
  · have h0 := eq_zero_of_isIdempotentElem_of_mem_jacobson hidem hJ
    apply hf.ne_zero
    calc f = α * β * (α * β) := by rw [hαβ, hfi]
      _ = α * (β * α) * β := by simp only [mul_assoc]
      _ = 0 := by rw [h0, mul_zero, zero_mul]
  · refine hne ⟨α, β, ?_⟩
    rw [hβf]
    calc e = β * α * w := hw.symm
      _ = β * α * (β * α) * w := by rw [hidem.eq]
      _ = β * α * e := by rw [mul_assoc (β * α), hw]
      _ = β * α := hbae

/-- **Annihilator step.** If `f` is local, `0 ≠ a ∈ Rf` and `g ∈ fR` with `a g = 0`,
then `g f ∈ J` (otherwise `g f` is invertible in `fRf` and `a = a f = 0`). -/
theorem mul_mem_jacobson_of_mul_eq_zero {f a g : R} (hf : IsLocalIdempotent f) (ha : a ≠ 0)
    (haf : a * f = a) (hfg : f * g = g) (hag : a * g = 0) : g * f ∈ Ring.jacobson R := by
  have hfi := hf.isIdempotentElem.eq
  rcases hf.mem_jacobson_or_isUnit (g * f) (by rw [← mul_assoc, hfg])
      (by rw [mul_assoc, hfi]) with h | ⟨v, -, -, hv, -⟩
  · exact h
  · exfalso
    apply ha
    calc a = a * f := haf.symm
      _ = a * (g * f * v) := by rw [hv]
      _ = a * g * f * v := by simp only [mul_assoc]
      _ = 0 := by rw [hag, zero_mul, zero_mul]

/-- Left FPF ∧ semiperfect ∧ ACC on right annihilators ⟹ finite right uniform
dimension. -/
theorem P_85_right (hfpf : P_79.left R) (h89 : P_89.right R) (h25 : P_25 R) : P_85.right R := by
  classical
  rintro ⟨N, hN0, hind⟩
  obtain ⟨k, ε, hc, hloc⟩ := DuoPInjective.exists_completeOrthogonalIdempotents_of_P_25 h25
  -- Step 1: a nonzero `b ∈ N m ∩ R εⱼ` for each `m`, then pigeonhole.
  have hstep : ∀ m, ∃ j b, MulOpposite.op b ∈ N m ∧ b ≠ 0 ∧ b * ε j = b := by
    intro m
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hN0 m)
    have hsum : x.unop = ∑ j, x.unop * ε j := by rw [← Finset.mul_sum, hc.complete, mul_one]
    obtain ⟨j, hj⟩ : ∃ j, x.unop * ε j ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hx0
      rw [← MulOpposite.op_unop x, hsum, Finset.sum_eq_zero fun j _ => hcon j,
        MulOpposite.op_zero]
    refine ⟨j, x.unop * ε j, ?_, hj, by rw [mul_assoc, (hc.idem j).eq]⟩
    have := (N m).smul_mem (MulOpposite.op (ε j)) hx
    simpa using this
  choose J b hbN hb0 hbε using hstep
  obtain ⟨j₀, hj₀⟩ := Finite.exists_infinite_fiber J
  have hS : (Set.ofPred (· ∈ J ⁻¹' {j₀})).Infinite := Set.infinite_coe_iff.mp hj₀
  let σ : ℕ → ℕ := Nat.nth (· ∈ J ⁻¹' {j₀})
  have hσ : StrictMono σ := Nat.nth_strictMono hS
  have hσJ : ∀ i, J (σ i) = j₀ := fun i => Nat.nth_mem_of_infinite hS i
  let f := ε j₀
  have hfl : IsLocalIdempotent f := hloc j₀
  have hfi : IsIdempotentElem f := hfl.isIdempotentElem
  let a : ℕ → R := fun i => b (σ i)
  have haf : ∀ i, a i * f = a i := fun i => by
    have := hbε (σ i); rwa [hσJ] at this
  have ha0 : ∀ i, a i ≠ 0 := fun i => hb0 _
  -- Step 2: DCC on the left annihilators `l(a₀, …, a_{n-1})`.
  let Lset : ℕ → Set R := fun n => {s | ∀ i < n, s * a i = 0}
  let C : ℕ → Set Rᵐᵒᵖ := fun n => {t | ∀ s ∈ Lset n, s * t.unop = 0}
  have hann : ∀ n, ∃ X : Set Rᵐᵒᵖ, C n = {t : Rᵐᵒᵖ | ∀ x ∈ X, t * x = 0} := fun n => by
    refine ⟨MulOpposite.unop ⁻¹' Lset n, Set.ext fun t => ?_⟩
    simp only [C, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · intro h x hx
      rw [← MulOpposite.unop_eq_zero_iff, MulOpposite.unop_mul]
      exact h _ hx
    · intro h s hs
      have := congrArg MulOpposite.unop (h (MulOpposite.op s) hs)
      simpa using this
  have hmono : ∀ n, C n ⊆ C (n + 1) := fun n t ht s hs =>
    ht s fun i hi => hs i (by omega)
  obtain ⟨M, hM⟩ := h89 C hann hmono
  have hlastM : ∀ s ∈ Lset M, s * a M = 0 := by
    have : MulOpposite.op (a M) ∈ C (M + 1) := fun s hs => hs M (by omega)
    exact hM this
  -- Step 3: independence of the `aᵢ R`.
  have hindσ : iSupIndep fun i : Fin (M + 1) => N (σ i) :=
    hind.comp (hσ.injective.comp Fin.val_injective)
  have hindep : ∀ g : Fin (M + 1) → R, ∑ i : Fin (M + 1), a i.val * g i = 0 →
      ∀ i : Fin (M + 1), a i.val * g i = 0 := by
    intro g hg i
    have := eq_zero_of_sum_eq_zero_of_iSupIndep hindσ
      (z := fun i : Fin (M + 1) => MulOpposite.op (a i.val * g i)) (s := Finset.univ)
      (fun i _ => by
        have := (N (σ i)).smul_mem (MulOpposite.op (g i)) (hbN (σ i))
        simpa using this)
      (by rw [← Finset.op_sum, hg, MulOpposite.op_zero]) (Finset.mem_univ i)
    simpa using congrArg MulOpposite.unop this
  -- The class idempotent `F`.
  let Sc : Finset (Fin k) := Finset.univ.filter fun j => ∃ α β : R, ε j = β * f * α
  let F : R := ∑ j ∈ Sc, ε j
  have hFi : IsIdempotentElem F := hc.toOrthogonalIdempotents.isIdempotentElem_sum
  have h1F : 1 - F = ∑ j ∈ Finset.univ.filter (fun j => ¬ ∃ α β : R, ε j = β * f * α), ε j := by
    rw [← hc.complete, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j => ∃ α β : R, ε j = β * f * α)]
    abel
  have hF : ∀ r, (∀ x, r * x * f = 0) → (∀ x, r * x * (1 - F) = 0) → r = 0 := by
    intro r hr1 hr2
    have hrF : r * F = 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun j hj => ?_
      obtain ⟨α, β, hαβ⟩ := (Finset.mem_filter.mp hj).2
      rw [hαβ, ← mul_assoc, ← mul_assoc, hr1, zero_mul]
    calc r = r * F + r * 1 * (1 - F) := by noncomm_ring
      _ = 0 := by rw [hrF, hr2, add_zero]
  obtain ⟨n, u, g, y, h, hg1, hgsum, hFh, hsum⟩ :=
    exists_trace_decomp hfpf (Fin.last M) hfi hFi (fun i : Fin (M + 1) => a i)
      (fun i => haf i)
      (fun s hs => hlastM s fun i hi => hs ⟨i, by omega⟩ (by
        intro heq; have := congrArg Fin.val heq; simp at this; omega))
      hF
  -- Step 4: `f = f · 1 · f ∈ J`.
  apply hfl.not_mem_jacobson
  have hfg : ∀ k' i, f * g k' i = g k' i := fun k' i => by
    have := hg1 k' i; rw [sub_mul, one_mul, sub_eq_zero] at this; exact this.symm
  have hfh : ∀ k', h k' = (1 - F) * h k' := fun k' => by
    rw [sub_mul, one_mul, hFh, sub_zero]
  have : f = f * (∑ k', (∑ i, u k' i * g k' i + y k' * h k')) * f := by
    rw [hsum, mul_one, hfi.eq]
  rw [this, Finset.mul_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun k' _ => ?_
  rw [mul_add, add_mul]
  refine add_mem ?_ ?_
  · rw [Finset.mul_sum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hJ := mul_mem_jacobson_of_mul_eq_zero hfl (ha0 i) (haf i) (hfg k' i)
      (hindep (g k') (hgsum k') i)
    have := Ideal.mul_mem_left _ (f * u k' i) hJ
    simpa only [mul_assoc] using this
  · rw [hfh, h1F, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun j hj => ?_
    have := mul_mem_jacobson_of_not_class hfl (hloc j) (Finset.mem_filter.mp hj).2 (y k') (h k')
    simpa only [mul_assoc] using this

end FPFSemiperfectFud

/-! # `T_101031` — left FPF ∧ semiperfect ∧ ACC on right annihilators ⟹ finite right uniform
dimension

No citation: this project's own proof. The same-side statement
(semiperfect right FPF ⟹ right fud) is Faticoni, *Semi-perfect FPF rings and applications* (J.
Algebra 1987), (1.3); the cross-side statement here was not found in the literature.

**Proof** (`FPFSemiperfectFud.P_85_right`). Let `1 = ∑ εⱼ` be complete orthogonal local
idempotents and suppose `N₀, N₁, …` is an independent family of nonzero right ideals.
1. Pigeonhole a single `f = ε_{j₀}` and nonzero `aᵢ ∈ N_{σ i} ∩ R f`.
2. The right annihilators `r(l(a₀, …, a_{n-1}))` ascend, so ACC on right annihilators gives `M`
   with `l(a₀, …, a_{M-1}) ⊆ l(a_M)`.
3. *Trace lemma* (`exists_trace_decomp`): `F` = the sum of the `εⱼ` of the form `β f α`. The
   FPF test on the faithful module `(Rf)^{M+1} / R(a₀, …, a_M) ⊕ R / RF` gives
   `1 = ∑ (u g + y h)` with `g ∈ fR ∩ r(aᵢ)` (independence of the `aᵢ R`) and `h ∈ (1 - F) R`.
4. Multiply by `f` on both sides: each `g f` is a non-unit of the local corner `fRf` (it kills
   `aᵢ ≠ 0`), and each `f y εⱼ h f` (`εⱼ` not of the form `β f α`) is a non-unit by the corner
   exchange argument. So `f ∈ J`, a contradiction.
-/

variable {R : Type u} [Ring R]

/-- **T_101031** (side codes `2:79 ∧ 3:89 ∧ 0:25 ⟹ 3:85`). -/
@[dart_ring_theorem]
theorem T_101031 : P_79.left R ∧ P_89.right R ∧ P_25 R → P_85.right R :=
  fun ⟨h79, h89, h25⟩ => FPFSemiperfectFud.P_85_right h79 h89 h25

/-- **T_101031, mirror** (side codes `3:79 ∧ 2:89 ∧ 0:25 ⟹ 2:85`). -/
theorem T_101031_left : P_79.right R ∧ P_89.left R ∧ P_25 R → P_85.left R :=
  fun ⟨h79, h89, h25⟩ => (RingProperty.left_iff_right_op R).mpr
    (T_101031 (R := Rᵐᵒᵖ) ⟨h79, (RingProperty.left_iff_right_op R).mp h89, P_25.symmetric h25⟩)

end DartLean
