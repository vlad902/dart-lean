module

public import DartLean.Slop.RingProperties.P_18.Def
public import DartLean.Slop.RingProperties.P_28.Def
public import DartLean.Slop.Injectivity.SocleTopDecomposition

@[expose] public section

universe u

namespace DartLean

/-! # `T_100890` — primary ∧ quasi-Frobenius ⟹ Frobenius

**Proof.**  This project's own argument; no source states it in this form (it is the special case "one isomorphism class of simple modules"
of the Nakayama-permutation picture, Lam, *Lectures on Modules and Rings*, §16).  Let `R` be QF
(`P_19`) and primary (`P_28`: semiprimary with `R ⧸ J` simple).  `P_18` asks for
`soc(_R R) ≅ R ⧸ J` as left modules.

1. Write `1 = ∑ eᵢ` with orthogonal idempotents whose tops `R ⧸ topKernel eᵢ ≅ Reᵢ/Jeᵢ` are simple
   (`exists_completeOrthogonalIdempotents_isMaximal_topKernel`).  Then
   `R ⧸ J ≅ ∏ᵢ R ⧸ topKernel eᵢ` via `x ↦ (x̄)ᵢ` (kernel `⋂ topKernel eᵢ = J`, surjective by
   `x = ∑ xᵢ eᵢ`).
2. Each `Reᵢ` is injective indecomposable with a simple essential socle `Sᵢ`
   (`exists_isSimpleModule_isEssentialIn`), and `soc(R) ∩ Reᵢ = Sᵢ` (it is semisimple, and every
   simple submodule of `Reᵢ` meets `Sᵢ`).  Since `soc(R) = r(J)` is a right ideal,
   `s ↦ (s eᵢ)ᵢ` is an isomorphism `soc(R) ≅ ∏ᵢ Sᵢ`.  Steps 1–2 are
   `exists_socle_equiv_pi_of_injective`.
3. *Primary.*  All tops are isomorphic: for `i, j`, simplicity of `R ⧸ J` gives `a` with
   `eᵢ a eⱼ ∉ J`, and `y ↦ y eᵢ a eⱼ` induces `R ⧸ topKernel eᵢ ≅ R ⧸ topKernel eⱼ`.  Every simple
   module is a top, so `Sᵢ ≅ R ⧸ topKernel eᵢ` for every `i`.  Hence `soc(R) ≅ R ⧸ J`.
-/

namespace PrimaryQF

variable {R : Type u} [Ring R]

/-- In a ring with `R ⧸ J` simple, `e a f ∉ J` for some `a`, whenever `e, f ∉ J`. -/
theorem exists_mul_mul_notMem [IsSimpleRing (R ⧸ Ring.jacobson R)] {e f : R}
    (he : e ∉ Ring.jacobson R) (hf : f ∉ Ring.jacobson R) :
    ∃ a : R, e * a * f ∉ Ring.jacobson R := by
  by_contra h
  push Not at h
  set π := Ideal.Quotient.mk (Ring.jacobson R) with hπ
  let T : TwoSidedIdeal (R ⧸ Ring.jacobson R) := TwoSidedIdeal.mk' {y | ∀ b, y * b * π f = 0}
    (fun b => by simp)
    (fun {x y} hx hy b => by rw [add_mul, add_mul, hx b, hy b, add_zero])
    (fun {x} hx b => by rw [neg_mul, neg_mul, hx b, neg_zero])
    (fun {x y} hy b => by rw [mul_assoc x y b, mul_assoc x, hy b, mul_zero])
    (fun {x y} hx b => by rw [mul_assoc x y b, hx (y * b)])
  have hmemT : ∀ y, y ∈ T ↔ ∀ b, y * b * π f = 0 := fun y => TwoSidedIdeal.mem_mk' _ _ _ _ _ _ y
  rcases eq_bot_or_eq_top T with hT | hT
  · have hm : π e ∈ T := by
      rw [hmemT]
      intro b
      obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b
      rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact h b'
    rw [hT, TwoSidedIdeal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hm
    exact he hm
  · have hm : (1 : R ⧸ Ring.jacobson R) ∈ T := hT ▸ TwoSidedIdeal.mem_top _
    have := (hmemT 1).mp hm 1
    rw [one_mul, one_mul, Ideal.Quotient.eq_zero_iff_mem] at this
    exact hf this

/-- An idempotent with a simple top is not in the Jacobson radical. -/
theorem notMem_jacobson {g : R} (hm : (topKernel R g).IsMaximal) : g ∉ Ring.jacobson R :=
  fun hgJ => hm.ne_top ((Ideal.eq_top_iff_one _).mpr (mem_topKernel.mpr (by rwa [one_mul])))

/-- **In a primary ring all tops are isomorphic.** -/
theorem nonempty_quot_topKernel_equiv [IsSimpleRing (R ⧸ Ring.jacobson R)] {e f : R}
    (hfi : IsIdempotentElem f) (he : (topKernel R e).IsMaximal) (hf : (topKernel R f).IsMaximal) :
    Nonempty ((R ⧸ topKernel R e) ≃ₗ[R] (R ⧸ topKernel R f)) := by
  obtain ⟨a, ha⟩ := exists_mul_mul_notMem (notMem_jacobson he) (notMem_jacobson hf)
  set x := e * a * f with hx
  have hxf : x * f = x := by rw [hx, mul_assoc, hfi.eq]
  have hx0 : (Submodule.Quotient.mk x : R ⧸ topKernel R f) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero, mem_topKernel, hxf]
    exact ha
  have : IsSimpleModule R (R ⧸ topKernel R f) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hf)
  set g : R →ₗ[R] (R ⧸ topKernel R f) :=
    LinearMap.toSpanSingleton R (R ⧸ topKernel R f) (Submodule.Quotient.mk x) with hgdef
  have hg : ∀ y, g y = Submodule.Quotient.mk (y * x) := fun y => by
    rw [hgdef, LinearMap.toSpanSingleton_apply, ← Submodule.Quotient.mk_smul, smul_eq_mul]
  have hsurj : Function.Surjective g := IsSimpleModule.toSpanSingleton_surjective R hx0
  have hle : topKernel R e ≤ LinearMap.ker g := by
    intro y hy
    rw [LinearMap.mem_ker, hg, Submodule.Quotient.mk_eq_zero, mem_topKernel]
    have : y * x * f = (y * e) * (a * f * f) := by simp only [hx, mul_assoc]
    rw [this]
    exact Ideal.mul_mem_right _ _ (mem_topKernel.mp hy)
  have hne : LinearMap.ker g ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ LinearMap.ker g := htop ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, hg, one_mul] at h1
    exact hx0 h1
  have hker : LinearMap.ker g = topKernel R e := (he.eq_of_le hne hle).symm
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (g.quotKerEquivOfSurjective hsurj)⟩

/-- **Main lemma.**  A primary quasi-Frobenius ring has `soc(_R R) ≅ R ⧸ J(R)`. -/
theorem nonempty_socle_equiv (hqf : P_19 R) (hp : P_28 R) :
    Nonempty (↥(Ring.socle R) ≃ₗ[R] (R ⧸ Ring.jacobson R)) := by
  have : IsSemiprimaryRing R := hp.1
  have : IsSimpleRing (R ⧸ Ring.jacobson R) := hp.2
  obtain ⟨n, e, hcomp, hmaxi, W, hWsimple, -, ⟨G⟩, ⟨F⟩⟩ := exists_socle_equiv_pi_of_injective hqf.2
  -- Each `W i` is isomorphic to the top of `R eᵢ`.
  have hWtop : ∀ i, Nonempty (↥(W i) ≃ₗ[R] (R ⧸ topKernel R (e i))) := by
    intro i
    have := hWsimple i
    obtain ⟨k, ⟨φ⟩⟩ := exists_linearEquiv_quotient_topKernel hcomp hmaxi ↥(W i)
    obtain ⟨ψ⟩ := nonempty_quot_topKernel_equiv (hcomp.idem i) (hmaxi k) (hmaxi i)
    exact ⟨φ.symm.trans ψ⟩
  let H := fun i => (hWtop i).some
  exact ⟨(G.trans (LinearEquiv.piCongrRight H)).trans F.symm⟩

end PrimaryQF

variable {R : Type u} [Ring R]

/-- **T_100890** (matching `T_100890/LOG.yaml`): *primary ∧ quasi-Frobenius ⟹ Frobenius.* -/
@[dart_ring_theorem]
theorem T_100890 : P_28 R ∧ P_19 R → P_18 R := by
  rintro ⟨hp, hqf⟩
  exact ⟨hqf, PrimaryQF.nonempty_socle_equiv hqf hp⟩

end DartLean
