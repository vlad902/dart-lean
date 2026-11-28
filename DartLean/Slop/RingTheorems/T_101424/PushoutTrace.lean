module

public import DartLean.Slop.RingTheorems.T_101424.SocleTrace
public import DartLean.Slop.Injectivity.PInjective

@[expose] public section

namespace DartLean.ZornFPFSimpleInjective

/-! # Finitely generated pushouts and their traces -/

universe u
variable {R : Type u} [Ring R]
variable {A B D : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup D] [Module R D]

noncomputable def graph (f : D →ₗ[R] A) (g : D →ₗ[R] B) : Submodule R (A × B) :=
  LinearMap.range (f.prod (-g))

abbrev Pushout (f : D →ₗ[R] A) (g : D →ₗ[R] B) := (A × B) ⧸ graph f g

namespace Pushout

variable (f : D →ₗ[R] A) (g : D →ₗ[R] B)

noncomputable def inl : A →ₗ[R] Pushout f g :=
  (graph f g).mkQ.comp (LinearMap.inl R A B)

noncomputable def inr : B →ₗ[R] Pushout f g :=
  (graph f g).mkQ.comp (LinearMap.inr R A B)

theorem inl_injective (hg : Function.Injective g) : Function.Injective (inl f g) := by
  refine (LinearMap.ker_eq_bot).mp (eq_bot_iff.mpr fun a ha => ?_)
  obtain ⟨d, hd⟩ := (Submodule.Quotient.mk_eq_zero (graph f g)).mp
    (LinearMap.mem_ker.mp ha)
  have h₁ : f d = a := congrArg Prod.fst hd
  have h₂ : -g d = 0 := congrArg Prod.snd hd
  have hd₀ := hg (by simpa using h₂ : g d = g 0)
  exact (Submodule.mem_bot R).mpr (by rw [← h₁, hd₀, map_zero])

theorem inr_injective (hf : Function.Injective f) : Function.Injective (inr f g) := by
  refine (LinearMap.ker_eq_bot).mp (eq_bot_iff.mpr fun b hb => ?_)
  obtain ⟨d, hd⟩ := (Submodule.Quotient.mk_eq_zero (graph f g)).mp
    (LinearMap.mem_ker.mp hb)
  have h₁ : f d = 0 := congrArg Prod.fst hd
  have h₂ : -g d = b := congrArg Prod.snd hd
  have hd₀ := hf (by simpa using h₁ : f d = f 0)
  exact (Submodule.mem_bot R).mpr (by rw [← h₂, hd₀, map_zero, neg_zero])

theorem relation (x : D) : inl f g (f x) = inr f g (g x) := by
  change Submodule.Quotient.mk (f x, (0 : B)) =
    Submodule.Quotient.mk ((0 : A), g x)
  refine (Submodule.Quotient.eq _).mpr ⟨x, ?_⟩
  ext <;> simp

theorem exists_repr (z : Pushout f g) : ∃ a b, z = inl f g a + inr f g b := by
  obtain ⟨⟨a, b⟩, rfl⟩ := (graph f g).mkQ_surjective z
  refine ⟨a, b, ?_⟩
  change (graph f g).mkQ (a, b) = (graph f g).mkQ (a, 0) + (graph f g).mkQ (0, b)
  rw [← map_add]
  simp

end Pushout

theorem faithful_of_linear_injective {M : Type u} [AddCommGroup M] [Module R M]
    (f : R →ₗ[R] M) (hf : Function.Injective f) : FaithfulSMul R M := by
  refine faithful_of_kills_zero M fun a ha => hf ?_
  have he := ha (f 1)
  rwa [← map_smul, smul_eq_mul, mul_one, ← map_zero f] at he

/-- A trace identity separates ideals with zero intersection. For a left ideal L
disjoint from W, each component of the resulting sum agrees on W with multiplication
by an element of the right annihilator of L. -/
theorem graph_trace (hF : P_79.left R) (W L : Ideal R) (hWL : Disjoint W L) :
    ∃ (n : ℕ) (c d r s : Fin n → R), (∑ i, (r i * c i + s i * d i) = 1) ∧
      (∀ i l, l ∈ L → l * d i = 0) ∧
      (∀ i w, w ∈ W → w * c i = w * d i) := by
  classical
  let f := W.subtype
  let g := L.mkQ.comp f
  have hg : Function.Injective g := by
    refine LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun w hw => ?_)
    have hL : (w : R) ∈ L :=
      (Submodule.Quotient.mk_eq_zero L).mp (LinearMap.mem_ker.mp hw)
    exact (Submodule.mem_bot R).mpr (Subtype.ext (Submodule.disjoint_def.mp hWL _ w.property hL))
  have : FaithfulSMul R (Pushout f g) :=
    faithful_of_linear_injective _ (Pushout.inl_injective f g hg)
  obtain ⟨n, k, x, hk⟩ := exists_finite_trace hF (Pushout f g)
  choose r t ht using fun i => Pushout.exists_repr f g (x i)
  choose s hs using fun i => L.mkQ_surjective (t i)
  let c : Fin n → R := fun i => k i (Pushout.inl f g 1)
  let d : Fin n → R := fun i => k i (Pushout.inr f g (L.mkQ 1))
  refine ⟨n, c, d, r, s, ?_, ?_, ?_⟩
  · rw [← hk]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ht, ← hs i, map_add]
    have hc := LinearMap.congr_fun (eq_mulRight_one ((k i).comp (Pushout.inl f g))) (r i)
    have hd := quotient_map_apply L ((k i).comp (Pushout.inr f g)) (s i)
    exact congrArg₂ (· + ·) hc.symm hd.symm
  · intro i l hl
    exact quotient_map_kills L ((k i).comp (Pushout.inr f g)) hl
  · intro i w hw
    have he := congrArg (k i) (Pushout.relation f g (⟨w, hw⟩ : W))
    have hc := LinearMap.congr_fun (eq_mulRight_one ((k i).comp (Pushout.inl f g))) w
    have hd := quotient_map_apply L ((k i).comp (Pushout.inr f g)) w
    change k i (Pushout.inl f g w) = w * c i at hc
    change k i (Pushout.inr f g (L.mkQ w)) = w * d i at hd
    exact hc.symm.trans (he.trans hd)

end DartLean.ZornFPFSimpleInjective
