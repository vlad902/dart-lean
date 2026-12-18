module

public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.ChainConditions.LocalIdempotents

/-! # Trace tests and local idempotents in left FPF rings -/

@[expose] public section

universe u

namespace DartLean

namespace FPFTrace

variable {R : Type u} [Ring R]

/-- **The FPF trace decomposition.**  If `(Fin m → R) ⧸ K` is faithful, a left FPF ring writes
`1 = ∑ᵢ gᵢ(pᵢ)` with each `gᵢ : Rᵐ → R` linear and vanishing on `K`. -/
theorem exists_sum_eq_one (h79 : P_79.{u}.left R) {m : ℕ} (K : Submodule R (Fin m → R))
    (hf : FaithfulSMul R ((Fin m → R) ⧸ K)) :
    ∃ (n : ℕ) (g : Fin n → (Fin m → R) →ₗ[R] R) (p : Fin n → Fin m → R),
      (∀ i, ∀ k ∈ K, g i k = 0) ∧ ∑ i, g i (p i) = 1 := by
  obtain ⟨n, f, hfs⟩ := h79 ((Fin m → R) ⧸ K) (Module.Finite.quotient R K) hf
  obtain ⟨v, hv⟩ := hfs 1
  choose p hp using fun i => Submodule.Quotient.mk_surjective K (v i)
  refine ⟨n, fun i => f ∘ₗ LinearMap.single R (fun _ => (Fin m → R) ⧸ K) i ∘ₗ K.mkQ, p,
    fun i k hk => ?_, ?_⟩
  · simp [(Submodule.Quotient.mk_eq_zero K).mpr hk]
  · rw [← hv]
    conv_rhs => rw [← Finset.univ_sum_single v, map_sum]
    simp [hp]

end FPFTrace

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

end FPFSemiperfectFud

end DartLean
