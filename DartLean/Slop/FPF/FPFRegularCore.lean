module

public import DartLean.Slop.FPF.FPFSocleFinite
public import DartLean.Slop.RingProperties.P_75.Def
public import DartLean.Slop.RingProperties.P_11.Def
public import DartLean.Slop.ChainConditions.Goldie

@[expose] public section

universe u

namespace DartLean

/-! # Regular elements in two-sided cores and ideals of V-rings -/

namespace FPFRegularCore

variable {B : Type u} [Ring B]

/-- **Villamayor's lemma** (left V ring): a two-sided ideal containing an element `c` with
`l(c) = 0` is the whole ring. -/
theorem eq_top_of_vRing (hV : P_75.{u}.left B) {L : Ideal B} (hL : FPFSocle.RightClosed L)
    {c : B} (hcL : c ∈ L) (hc : ∀ r : B, r * c = 0 → r = 0) : L = ⊤ := by
  by_contra hne
  obtain ⟨M, hM, hLM⟩ := Ideal.exists_le_maximal L hne
  have : IsSimpleModule B (B ⧸ M) :=
    isSimpleModule_iff_isCoatom.mpr ((Ideal.isMaximal_def).mp hM)
  have hB : Module.Baer B (B ⧸ M) := P75.baer_of_simple hV
  let φ : B →ₗ[B] B := LinearMap.mulRight B c
  have hφ : Function.Injective φ := fun x y h => by
    have h' : x * c = y * c := h
    exact sub_eq_zero.mp (hc _ (by rw [sub_mul, h', sub_self]))
  let e : B ≃ₗ[B] LinearMap.range φ := LinearEquiv.ofInjective φ hφ
  let g : LinearMap.range φ →ₗ[B] B ⧸ M := M.mkQ ∘ₗ e.symm.toLinearMap
  obtain ⟨g', hg'⟩ := hB (LinearMap.range φ) g
  have hc' : c ∈ LinearMap.range φ := ⟨1, one_mul c⟩
  have he : e.symm ⟨c, hc'⟩ = 1 := by
    rw [LinearEquiv.symm_apply_eq]
    ext
    simp [e, φ]
  have h1 : g' c = Submodule.Quotient.mk 1 := by
    rw [hg' c hc']
    simp [g, he]
  obtain ⟨s, hs⟩ := Submodule.Quotient.mk_surjective M (g' 1)
  have h2 : g' c = Submodule.Quotient.mk (c * s) := by
    rw [← smul_eq_mul, Submodule.Quotient.mk_smul, hs, ← map_smul, smul_eq_mul, mul_one]
  have h3 : (1 : B) - c * s ∈ M := (Submodule.Quotient.eq M).mp (h1.symm.trans h2)
  have h4 : c * s ∈ M := hLM (hL c hcL s)
  apply hM.ne_top
  rw [Ideal.eq_top_iff_one]
  simpa using M.add_mem h3 h4

/-- **Boundedness for left FPF** (semiprime, left nonsingular, finite left uniform dimension):
for regular `a`, the largest two-sided ideal inside `B a` contains a regular element. -/
theorem exists_reg_core (hsemi : P_11 B) (hns : IsLeftNonsingular B)
    (hdim : HasFiniteUniformDimension B B) (hfpf : P_79.{u}.left B) {a : B}
    (ha : a ∈ nonZeroDivisors B) :
    ∃ c ∈ nonZeroDivisors B, ∀ t, c * t ∈ Ideal.span {a} := by
  set E : Ideal B := Ideal.span {a}
  set C : Ideal B := FPFSocle.core E
  suffices hC : IsEssential C by
    obtain ⟨c, hcC, hc⟩ := Goldie.exists_mem_nonZeroDivisors_of_isEssential hsemi hns hdim hC
    exact ⟨c, hc, hcC⟩
  intro L hL hCL
  let K : Ideal B :=
    { carrier := {y | ∀ x ∈ C, x * y = 0}
      add_mem' := fun hy hz x hx => by rw [mul_add, hy x hx, hz x hx, add_zero]
      zero_mem' := fun x _ => mul_zero x
      smul_mem' := fun r y hy x hx => by
        rw [smul_eq_mul, ← mul_assoc]
        exact hy _ (FPFSocle.rightClosed_core E x hx r) }
  have hmemK : ∀ y, y ∈ K ↔ ∀ x ∈ C, x * y = 0 := fun _ => Iff.rfl
  have hKrc : ∀ y ∈ K, ∀ t, y * t ∈ K := fun y hy t x hx => by
    rw [← mul_assoc, (hmemK y).1 hy x hx, zero_mul]
  have hLK : L ≤ K := fun y hy x hx => by
    have hm : x * y ∈ C ⊓ L := ⟨FPFSocle.rightClosed_core E x hx y, L.smul_mem x hy⟩
    rw [hCL, Submodule.mem_bot] at hm
    exact hm
  apply hL
  rw [eq_bot_iff]
  refine le_trans hLK fun y hy => ?_
  rw [Submodule.mem_bot]
  -- The faithful module `B/E × B/K`.
  have hfaith : FaithfulSMul B ((B ⧸ E) × (B ⧸ K)) := by
    refine ⟨fun {r r'} h => ?_⟩
    have hd : ∀ m : (B ⧸ E) × (B ⧸ K), (r - r') • m = 0 := fun m => by
      rw [sub_smul, h m, sub_self]
    have hdC : r - r' ∈ C := fun t => by
      have := congrArg Prod.fst (hd (Submodule.Quotient.mk t, 0))
      rw [Prod.smul_fst, ← Submodule.Quotient.mk_smul, smul_eq_mul] at this
      exact (Submodule.Quotient.mk_eq_zero E).mp this
    have hdK : r - r' ∈ K := by
      have := congrArg Prod.snd (hd (0, Submodule.Quotient.mk 1))
      rw [Prod.smul_snd, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one] at this
      exact (Submodule.Quotient.mk_eq_zero K).mp this
    refine sub_eq_zero.mp (hsemi _ fun s => ?_)
    exact (hmemK _).1 hdK _ (FPFSocle.rightClosed_core E _ hdC s)
  obtain ⟨n, f, hf⟩ := hfpf ((B ⧸ E) × (B ⧸ K)) inferInstance hfaith
  -- `f` kills the `B/E` coordinates.
  have hk : ∀ k, f (Pi.single k (Submodule.Quotient.mk 1, 0)) = 0 := fun k => by
    have h0 : a • (Pi.single k (Submodule.Quotient.mk 1, 0) : Fin n → (B ⧸ E) × (B ⧸ K)) = 0 := by
      rw [← Pi.single_smul, Prod.smul_mk, smul_zero, ← Submodule.Quotient.mk_smul, smul_eq_mul,
        mul_one, (Submodule.Quotient.mk_eq_zero E).mpr (Ideal.mem_span_singleton_self a),
        Prod.mk_zero_zero, Pi.single_zero]
    have := congrArg f h0
    rw [map_smul, map_zero, smul_eq_mul] at this
    exact (mem_nonZeroDivisors_iff.mp ha).1 _ this
  have hE : ∀ k (x : B ⧸ E), f (Pi.single k (x, 0)) = 0 := fun k x => by
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective E x
    have : (Pi.single k (Submodule.Quotient.mk w, 0) : Fin n → (B ⧸ E) × (B ⧸ K)) =
        w • (Pi.single k (Submodule.Quotient.mk 1, 0)) := by
      rw [← Pi.single_smul, Prod.smul_mk, smul_zero, ← Submodule.Quotient.mk_smul, smul_eq_mul,
        mul_one]
    rw [this, map_smul, hk, smul_zero]
  obtain ⟨v, hv⟩ := hf 1
  have hyv : y • v = fun k => ((y • v k).1, 0) := by
    funext k
    refine Prod.ext rfl ?_
    obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective K (v k).2
    change y • (v k).2 = 0
    rw [← hw, ← Submodule.Quotient.mk_smul, smul_eq_mul]
    exact (Submodule.Quotient.mk_eq_zero K).mpr (hKrc y hy w)
  have := congrArg f hyv
  rw [map_smul, hv, smul_eq_mul, mul_one, ← Finset.univ_sum_single (fun k => ((y • v k).1, 0)),
    map_sum] at this
  simpa [hE] using this

end FPFRegularCore

end DartLean
